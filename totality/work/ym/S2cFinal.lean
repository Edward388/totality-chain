/-
  ym/S2cFinal — T27, cycle 38 (S2c, final): **the connected-component bound for ℤ₂ lattice gauge theory**, any dimension:
      G_W(P) ≤ ( Σ_{C connected to W} t^|C| [∂C = W] ) · G_0(P)
  where C runs over the plaquette masks that are their own swept component through the loop (comp C = C) — the surfaces
  link-connected to W — and G_0 is the closed-surface sum. With StrongZ2.wilson_le_surfaces (⟨W⟩ ≤ G_W/G_0) this bounds ⟨W⟩
  by a sum over connected surfaces only, independent of everything far from the loop.
    masks lemmas (mem_masks, distinct_masks), prodL / sum_prodL, filt / mem_filt, recomp (S = C ∨ R), GM_nn
    s2c       the bound
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.S2cIdem

namespace S2cFinal

open YMChain LinkIntegral GKS StrongZ2 S2cMask S2cComp S2cIter S2cSplit S2cDec S2cIdem

theorem mem_append_l {A : Type} (x : A) : ∀ (a b : List A), memL x a → memL x (a ++ b)
  | [], _, h => absurd h id
  | y :: a, b, h => by
    rcases h with e | e
    · exact Or.inl e
    · exact Or.inr (mem_append_l x a b e)

theorem mem_append_r {A : Type} (x : A) : ∀ (a b : List A), memL x b → memL x (a ++ b)
  | [], _, h => h
  | _ :: a, b, h => Or.inr (mem_append_r x a b h)

theorem mem_map {A B : Type} (f : A → B) (x : A) : ∀ l : List A, memL x l → memL (f x) (l.map f)
  | [], h => absurd h id
  | y :: l, h => by
    rcases h with e | e
    · exact Or.inl (by rw [e])
    · exact Or.inr (mem_map f x l e)

theorem mem_masks : ∀ m : List Bool, memL m (masks m.length)
  | [] => Or.inl rfl
  | b :: m => by
    show memL (b :: m) ((masks m.length).map (fun m => false :: m) ++ (masks m.length).map (fun m => true :: m))
    cases b with
    | false => exact mem_append_l _ _ _ (mem_map (fun m => false :: m) m _ (mem_masks m))
    | true => exact mem_append_r _ _ _ (mem_map (fun m => true :: m) m _ (mem_masks m))

theorem mem_map_inv {A B : Type} (f : A → B) (y : B) : ∀ l : List A, memL y (l.map f) → ∃ x, memL x l ∧ f x = y
  | [], h => absurd h id
  | x :: l, h => by
    rcases h with e | e
    · exact ⟨x, Or.inl rfl, e.symm⟩
    · obtain ⟨z, hz, ez⟩ := mem_map_inv f y l e
      exact ⟨z, Or.inr hz, ez⟩

theorem mem_append_inv {A : Type} (x : A) : ∀ (a b : List A), memL x (a ++ b) → memL x a ∨ memL x b
  | [], _, h => Or.inr h
  | _ :: a, b, h => by
    rcases h with e | e
    · exact Or.inl (Or.inl e)
    · rcases mem_append_inv x a b e with e' | e'
      · exact Or.inl (Or.inr e')
      · exact Or.inr e'

theorem distinct_map {A B : Type} (f : A → B) (hf : ∀ a b, f a = f b → a = b) : ∀ l : List A, distinctL l → distinctL (l.map f)
  | [], _ => trivial
  | x :: l, h => ⟨fun hm => by
      obtain ⟨z, hz, ez⟩ := mem_map_inv f (f x) l hm
      exact h.1 (by rw [← hf z x ez]; exact hz), distinct_map f hf l h.2⟩

theorem distinct_append {A : Type} : ∀ (a b : List A), distinctL a → distinctL b → (∀ x, memL x a → ¬ memL x b) → distinctL (a ++ b)
  | [], _, _, hb, _ => hb
  | x :: a, b, ha, hb, hd => ⟨fun hm => by
      rcases mem_append_inv x a b hm with e | e
      · exact ha.1 e
      · exact hd x (Or.inl rfl) e,
    distinct_append a b ha.2 hb (fun y hy => hd y (Or.inr hy))⟩

theorem distinct_masks : ∀ k, distinctL (masks k)
  | 0 => ⟨fun h => h, trivial⟩
  | k + 1 => by
    show distinctL ((masks k).map (fun m => false :: m) ++ (masks k).map (fun m => true :: m))
    refine distinct_append _ _ (distinct_map _ (fun a b e => (List.cons.inj e).2) _ (distinct_masks k))
      (distinct_map _ (fun a b e => (List.cons.inj e).2) _ (distinct_masks k)) (fun x hx hx' => ?_)
    obtain ⟨u, _, eu⟩ := mem_map_inv _ x _ hx
    obtain ⟨v, _, ev⟩ := mem_map_inv _ x _ hx'
    have := eu.trans ev.symm
    exact Bool.noConfusion (List.cons.inj this).1

theorem len_masks : ∀ (k : Nat) (m : List Bool), memL m (masks k) → m.length = k
  | 0, m, h => by
    rcases h with e | e
    · rw [e]; rfl
    · exact absurd e id
  | k + 1, m, h => by
    rcases mem_append_inv m _ _ h with e | e
    · obtain ⟨u, hu, eu⟩ := mem_map_inv _ m _ e
      rw [← eu]; exact congrArg Nat.succ (len_masks k u hu)
    · obtain ⟨u, hu, eu⟩ := mem_map_inv _ m _ e
      rw [← eu]; exact congrArg Nat.succ (len_masks k u hu)

def prodL {A B : Type} : List A → List B → List (A × B)
  | [], _ => []
  | a :: as, bs => bs.map (fun b => (a, b)) ++ prodL as bs

theorem mem_prodL {A B : Type} (a : A) (b : B) : ∀ (as : List A) (bs : List B), memL a as → memL b bs → memL (a, b) (prodL as bs)
  | [], _, h, _ => absurd h id
  | x :: as, bs, ha, hb => by
    rcases ha with e | e
    · rw [e]; exact mem_append_l _ _ _ (mem_map (fun b => (x, b)) b bs hb)
    · exact mem_append_r _ _ _ (mem_prodL a b as bs e hb)

def filt {A : Type} (p : A → Bool) : List A → List A
  | [] => []
  | a :: l => if p a = true then a :: filt p l else filt p l

theorem mem_filt {A : Type} (p : A → Bool) (a : A) (hp : p a = true) : ∀ l : List A, memL a l → memL a (filt p l)
  | [], h => absurd h id
  | x :: l, h => by
    show memL a (if p x = true then x :: filt p l else filt p l)
    rcases h with e | e
    · rw [← e, FiniteRecChain.ite_pos' _ _ hp]; exact Or.inl rfl
    · by_cases hx : p x = true
      · rw [FiniteRecChain.ite_pos' _ _ hx]; exact Or.inr (mem_filt p a hp l e)
      · rw [FiniteRecChain.ite_neg' _ _ hx]; exact mem_filt p a hp l e

def orB : List Bool → List Bool → List Bool
  | [], _ => []
  | _ :: _, [] => []
  | c :: C, r :: R => (c || r) :: orB C R

theorem recomp : ∀ (S C : List Bool), S.length = C.length → leB C S → orB C (diffB S C) = S
  | [], [], _, _ => rfl
  | s :: S, c :: C, h, hl => by
    show (c || (s && !c)) :: orB C (diffB S C) = s :: S
    rw [recomp S C (Nat.succ.inj h) hl.2]
    cases c with
    | true => rw [hl.1 rfl]; rfl
    | false => cases s <;> rfl

section Main
variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem sumK_ext_mem {A : Type} (f g : A → R) : ∀ l : List A, (∀ x, memL x l → f x = g x) → sumK K f l = sumK K g l
  | [], _ => rfl
  | x :: l, h => by
    show K.add (f x) (sumK K f l) = K.add (g x) (sumK K g l)
    rw [h x (Or.inl rfl), sumK_ext_mem f g l (fun y hy => h y (Or.inr hy))]

theorem sum_prodL {A B : Type} (f : A → R) (g : B → R) : ∀ (as : List A) (bs : List B),
    sumK K (fun y => K.mul (f y.1) (g y.2)) (prodL as bs) = K.mul (sumK K f as) (sumK K g bs)
  | [], bs => (DetChain.zero_mul' K _).symm
  | a :: as, bs => by
    show sumK K (fun y => K.mul (f y.1) (g y.2)) (bs.map (fun b => (a, b)) ++ prodL as bs) = K.mul (K.add (f a) (sumK K f as)) (sumK K g bs)
    rw [sumK_append, sumK_map, sum_prodL f g as bs, K.mul_comm (K.add _ _), K.distrib, K.mul_comm _ (f a), K.mul_comm _ (sumK K f as), mul_sumK, mul_sumK]

theorem pw_nn (h1 : O.le K.zero K.one) (t : R) (ht : O.le K.zero t) : ∀ k, O.le K.zero (pwR K t k)
  | 0 => h1
  | k + 1 => O.mul_nonneg _ _ (pw_nn h1 t ht k) ht

theorem GM_nn (h1 : O.le K.zero K.one) (t : R) (ht : O.le K.zero t) (n : List Nat) (P : List (List Nat)) (m : List Bool)
    (hm : P.length = m.length) : O.le K.zero (GM K t n P m) := by
  rw [GM_eq K t n P m hm]
  apply O.mul_nonneg _ _ (pw_nn K O h1 t ht _)
  show O.le K.zero (if evenAll (selS n P m) = true then K.one else K.zero)
  cases evenAll (selS n P m) with
  | true => exact h1
  | false => exact O.le_refl _

theorem GM_nn' (h1 : O.le K.zero K.one) (t : R) (ht : O.le K.zero t) : ∀ (n : List Nat) (P : List (List Nat)) (m : List Bool),
    O.le K.zero (GM K t n P m)
  | n, [], _ => by
    show O.le K.zero (if evenAll n = true then K.one else K.zero)
    cases evenAll n with
    | true => exact h1
    | false => exact O.le_refl _
  | _, _ :: _, [] => O.le_refl _
  | n, q :: P, b :: m => by
    show O.le K.zero (if b = true then K.mul t (GM K t (zadd n q) P m) else GM K t n P m)
    by_cases hb : b = true
    · rw [FiniteRecChain.ite_pos' _ _ hb]; exact O.mul_nonneg _ _ ht (GM_nn' h1 t ht (zadd n q) P m)
    · rw [FiniteRecChain.ite_neg' _ _ hb]; exact GM_nn' h1 t ht n P m

def conn (P : List (List Nat)) (n : List Nat) (C : List Bool) : Bool := decide ((iter P C n P.length).1 = C)

/-- **S2c: G_W(P) ≤ (Σ_{C connected to W} t^|C|[∂C = W]) · G_0(P).** -/
theorem s2c (h1 : O.le K.zero K.one) (t : R) (ht : O.le K.zero t) (n : List Nat) (P : List (List Nat)) :
    O.le (G K t n P) (K.mul (sumK K (fun C => GM K t n P C) (filt (conn P n) (masks P.length))) (G K t [] P)) := by
  rw [G_eq K t P n, G_eq K t P []]
  have hlen : ∀ S, memL S (masks P.length) → P.length = S.length := fun S h => (len_masks _ S h).symm
  rw [sumK_ext_mem K _ (fun S => K.mul (GM K t n P (iter P S n P.length).1) (GM K t [] P (diffB S (iter P S n P.length).1)))
    (masks P.length) (fun S h => GM_fact K t n P S (hlen S h))]
  rw [← sum_prodL K (fun C => GM K t n P C) (fun Rr => GM K t [] P Rr)]
  refine InjSum.inj_le K O (fun y => K.mul (GM K t n P y.1) (GM K t [] P y.2)) ?_
    (fun S => ((iter P S n P.length).1, diffB S (iter P S n P.length).1)) (masks P.length) _ (distinct_masks _) ?_ ?_
  · intro y
    exact O.mul_nonneg _ _ (GM_nn' K O h1 t ht n P y.1) (GM_nn' K O h1 t ht [] P y.2)
  · intro S hS
    have hm := hlen S hS
    have hC : (iter P S n P.length).1.length = P.length := iter_len P S n hm _
    refine mem_prodL _ _ _ _ (mem_filt _ _ ?_ _ ?_) ?_
    · show decide _ = true
      exact decide_eq_true (comp_idem P S n hm)
    · have hm2 := mem_masks (iter P S n P.length).1
      rw [hC] at hm2; exact hm2
    · have hm3 := mem_masks (diffB S (iter P S n P.length).1)
      rw [len_diffB S _ (by rw [hC, hm]), ← hm] at hm3; exact hm3
  · intro S S' hS hS' e
    have hm := hlen S hS
    have hm' := hlen S' hS'
    have hc : (iter P S n P.length).1 = (iter P S' n P.length).1 := congrArg (fun y : List Bool × List Bool => y.1) e
    have hr : diffB S (iter P S n P.length).1 = diffB S' (iter P S' n P.length).1 := congrArg (fun y : List Bool × List Bool => y.2) e
    calc S = orB (iter P S n P.length).1 (diffB S (iter P S n P.length).1) :=
          (recomp S _ (by rw [iter_len P S n hm, hm]) (S2cDec.iter_le P S n hm _)).symm
      _ = orB (iter P S' n P.length).1 (diffB S' (iter P S' n P.length).1) := by rw [hr, hc]
      _ = S' := recomp S' _ (by rw [iter_len P S' n hm', hm']) (S2cDec.iter_le P S' n hm' _)

end Main

end S2cFinal

#print axioms S2cFinal.mem_append_l
#print axioms S2cFinal.mem_append_r
#print axioms S2cFinal.mem_map
#print axioms S2cFinal.mem_masks
#print axioms S2cFinal.mem_map_inv
#print axioms S2cFinal.mem_append_inv
#print axioms S2cFinal.distinct_map
#print axioms S2cFinal.distinct_append
#print axioms S2cFinal.distinct_masks
#print axioms S2cFinal.len_masks
#print axioms S2cFinal.prodL
#print axioms S2cFinal.mem_prodL
#print axioms S2cFinal.filt
#print axioms S2cFinal.mem_filt
#print axioms S2cFinal.orB
#print axioms S2cFinal.recomp
#print axioms S2cFinal.sumK_ext_mem
#print axioms S2cFinal.sum_prodL
#print axioms S2cFinal.pw_nn
#print axioms S2cFinal.GM_nn
#print axioms S2cFinal.GM_nn'
#print axioms S2cFinal.conn
#print axioms S2cFinal.s2c
