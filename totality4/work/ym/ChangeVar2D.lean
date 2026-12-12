/-
  ym/ChangeVar2D — T45, cycle 12 (exact 2D ℤ₂): the change of variables links ↔ plaquettes as sums.

  A column is a Bool list of length ny (all of them: LinkIntegral.bools ny); a field is a list of nx columns
  (all of them: LinkIntegralZN.cfgs (bools ny) nx).
    zx              columnwise xor
    sum_xor         Σ_{q ∈ bools n} G (zx q c) = Σ_q G q      (xor with a fixed column permutes the columns)
    linksL          rebuild link columns from a first column and plaquette columns (Planar.links, as lists)
    change_of_vars  Σ_{ps} F (linksL c ps) = Σ_{vs} F vs        over all fields of nx columns
    links_to_plaquettes   Σ_{vs} F (plaqL c vs) = Σ_{ps} F ps   (plaqL ∘ linksL = id on columns of length ny)
    two_d_factor    Σ_{link fields} Π_{plaquettes} f_{x,y}(U_p) = Π_{x,y} (f_{x,y}(true) + f_{x,y}(false))
  With Planar (bijection) and AreaLaw2D (independent plaquettes) this turns the sum over link fields into
  the sum over plaquette fields: the 2D ℤ₂ area law ⟨W(A)⟩ = tanh(β)^|A| on the link variables.

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.LinkIntegral
import ym.LinkIntegralZN

namespace ChangeVar2D

open YMChain LinkIntegral

variable {R : Type} (K : DetChain.CRing R)

def bx : Bool → Bool → Bool
  | true, b => !b
  | false, b => b

def zx : List Bool → List Bool → List Bool
  | [], _ => []
  | q :: qs, [] => q :: qs
  | q :: qs, c :: cs => bx q c :: zx qs cs

theorem sum_app' {A : Type} (f : A → R) : ∀ l m : List A, sumK K f (l ++ m) = K.add (sumK K f l) (sumK K f m)
  | [], m => (K.zero_add _).symm
  | a :: l, m => by
    show K.add (f a) (sumK K f (l ++ m)) = K.add (K.add (f a) (sumK K f l)) (sumK K f m)
    rw [sum_app' f l m, K.add_assoc]

theorem sum_map' {A B : Type} (f : B → R) (g : A → B) : ∀ l : List A, sumK K f (l.map g) = sumK K (fun a => f (g a)) l
  | [] => rfl
  | a :: l => by
    show K.add (f (g a)) (sumK K f (l.map g)) = K.add (f (g a)) (sumK K (fun a => f (g a)) l)
    rw [sum_map' f g l]

/-- **xor with a fixed column permutes the columns.** -/
theorem sum_xor : ∀ (n : Nat) (G : List Bool → R) (c : List Bool), c.length = n →
    sumK K (fun q => G (zx q c)) (bools n) = sumK K G (bools n)
  | 0, G, c, _ => rfl
  | n + 1, G, c, hc => by
    cases c with
    | nil => exact absurd hc (Nat.noConfusion)
    | cons c0 cs =>
      have hcs : cs.length = n := Nat.succ.inj hc
      show sumK K (fun q => G (zx q (c0 :: cs))) ((bools n).map (List.cons true) ++ (bools n).map (List.cons false))
        = sumK K G ((bools n).map (List.cons true) ++ (bools n).map (List.cons false))
      rw [sum_app', sum_app', sum_map', sum_map', sum_map', sum_map']
      show K.add (sumK K (fun q => G (bx true c0 :: zx q cs)) (bools n)) (sumK K (fun q => G (bx false c0 :: zx q cs)) (bools n))
        = K.add (sumK K (fun q => G (true :: q)) (bools n)) (sumK K (fun q => G (false :: q)) (bools n))
      rw [sum_xor n (fun q => G (bx true c0 :: q)) cs hcs, sum_xor n (fun q => G (bx false c0 :: q)) cs hcs]
      cases c0 with
      | false => rfl
      | true => exact K.add_comm _ _

theorem len_zx : ∀ (q c : List Bool), q.length = c.length → (zx q c).length = q.length
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: qs, _ :: cs, h => congrArg Nat.succ (len_zx qs cs (Nat.succ.inj h))

/-- Rebuild the link columns: column x+1 = plaquette column x xor link column x. -/
def linksL : List Bool → List (List Bool) → List (List Bool)
  | _, [] => []
  | c, q :: qs => zx q c :: linksL (zx q c) qs

theorem memL_app {A : Type} (a : A) : ∀ l m : List A, memL a (l ++ m) → memL a l ∨ memL a m
  | [], _, h => Or.inr h
  | _ :: l, m, h => by
    cases h with
    | inl e => exact Or.inl (Or.inl e)
    | inr h' =>
      cases memL_app a l m h' with
      | inl hl => exact Or.inl (Or.inr hl)
      | inr hm => exact Or.inr hm

theorem memL_map {A B : Type} (f : A → B) (a : B) : ∀ l : List A, memL a (l.map f) → ∃ b, memL b l ∧ a = f b
  | [], h => absurd h (fun z => z)
  | b :: l, h => by
    cases h with
    | inl e => exact ⟨b, Or.inl rfl, e⟩
    | inr h' => obtain ⟨b', hb', e⟩ := memL_map f a l h'; exact ⟨b', Or.inr hb', e⟩

theorem mem_bools_len : ∀ (n : Nat) (q : List Bool), memL q (bools n) → q.length = n
  | 0, q, h => by
    cases h with
    | inl e => rw [e]; rfl
    | inr h' => exact absurd h' (fun z => z)
  | n + 1, q, h => by
    cases memL_app q _ _ h with
    | inl hl =>
      obtain ⟨b, hb, e⟩ := memL_map (List.cons true) q (bools n) hl
      rw [e]; exact congrArg Nat.succ (mem_bools_len n b hb)
    | inr hr =>
      obtain ⟨b, hb, e⟩ := memL_map (List.cons false) q (bools n) hr
      rw [e]; exact congrArg Nat.succ (mem_bools_len n b hb)

theorem sumK_ext_mem {A : Type} (f g : A → R) : ∀ l : List A, (∀ a, memL a l → f a = g a) → sumK K f l = sumK K g l
  | [], _ => rfl
  | a :: l, h => by
    show K.add (f a) (sumK K f l) = K.add (g a) (sumK K g l)
    rw [h a (Or.inl rfl), sumK_ext_mem f g l (fun b hb => h b (Or.inr hb))]

/-- **Change of variables**: summing a function of the rebuilt link field over all plaquette fields equals
    summing it over all link fields (first column fixed). -/
theorem change_of_vars (ny : Nat) : ∀ (nx : Nat) (c : List Bool), c.length = ny → ∀ F : List (List Bool) → R,
    sumK K (fun ps => F (linksL c ps)) (LinkIntegralZN.cfgs (bools ny) nx)
      = sumK K F (LinkIntegralZN.cfgs (bools ny) nx)
  | 0, c, _, F => rfl
  | nx + 1, c, hc, F => by
    show sumK K (fun ps => F (linksL c ps)) (LinkIntegralZN.cons_all (bools ny) (LinkIntegralZN.cfgs (bools ny) nx))
      = sumK K F (LinkIntegralZN.cons_all (bools ny) (LinkIntegralZN.cfgs (bools ny) nx))
    rw [LinkIntegralZN.sum_cons_all, LinkIntegralZN.sum_cons_all]
    show sumK K (fun q => sumK K (fun qs => F (zx q c :: linksL (zx q c) qs)) (LinkIntegralZN.cfgs (bools ny) nx)) (bools ny)
      = sumK K (fun q => sumK K (fun vs => F (q :: vs)) (LinkIntegralZN.cfgs (bools ny) nx)) (bools ny)
    have inner : ∀ q, memL q (bools ny) →
        sumK K (fun qs => F (zx q c :: linksL (zx q c) qs)) (LinkIntegralZN.cfgs (bools ny) nx)
          = sumK K (fun vs => F (zx q c :: vs)) (LinkIntegralZN.cfgs (bools ny) nx) := fun q hq => by
      have hl : (zx q c).length = ny := by
        rw [len_zx q c ((mem_bools_len ny q hq).trans hc.symm)]; exact mem_bools_len ny q hq
      exact change_of_vars ny nx (zx q c) hl (fun vs => F (zx q c :: vs))
    rw [sumK_ext_mem K _ _ (bools ny) inner]
    exact sum_xor K ny (fun c' => sumK K (fun vs => F (c' :: vs)) (LinkIntegralZN.cfgs (bools ny) nx)) c hc

/-- Plaquette columns from link columns: column x = link column x+1 xor link column x. -/
def plaqL : List Bool → List (List Bool) → List (List Bool)
  | _, [] => []
  | c, v :: vs => zx v c :: plaqL v vs

theorem bx_inv (a b : Bool) : bx (bx a b) b = a := by cases a <;> cases b <;> rfl

theorem zx_inv : ∀ (q c : List Bool), q.length = c.length → zx (zx q c) c = q
  | [], _, _ => rfl
  | _ :: _, [], h => rfl
  | q0 :: qs, c0 :: cs, h => by
    show bx (bx q0 c0) c0 :: zx (zx qs cs) cs = q0 :: qs
    rw [bx_inv, zx_inv qs cs (Nat.succ.inj h)]

/-- `plaqL c (linksL c ps) = ps` when all columns have the length of `c`. -/
theorem plaq_links_L (n : Nat) : ∀ (ps : List (List Bool)) (c : List Bool), c.length = n →
    (∀ q, memL q ps → q.length = n) → plaqL c (linksL c ps) = ps
  | [], _, _, _ => rfl
  | q :: qs, c, hc, hq => by
    show zx (zx q c) c :: plaqL (zx q c) (linksL (zx q c) qs) = q :: qs
    have hq0 : q.length = n := hq q (Or.inl rfl)
    rw [zx_inv q c (hq0.trans hc.symm)]
    have hl : (zx q c).length = n := by rw [len_zx q c (hq0.trans hc.symm)]; exact hq0
    rw [plaq_links_L n qs (zx q c) hl (fun r hr => hq r (Or.inr hr))]

theorem mem_cfgs_len (n : Nat) : ∀ (nx : Nat) (ps : List (List Bool)),
    memL ps (LinkIntegralZN.cfgs (bools n) nx) → ∀ q, memL q ps → q.length = n := by
  intro nx
  induction nx with
  | zero =>
    intro ps hps q hq
    cases hps with
    | inl e => rw [e] at hq; exact absurd hq (fun z => z)
    | inr h => exact absurd h (fun z => z)
  | succ nx ih =>
    intro ps hps q hq
    -- ps ∈ cons_all (bools n) (cfgs nx): ps = v :: rest with v ∈ bools n, rest ∈ cfgs nx
    have key : ∀ V : List (List Bool), (∀ v, memL v V → v.length = n) →
        memL ps (LinkIntegralZN.cons_all V (LinkIntegralZN.cfgs (bools n) nx)) → ∀ q, memL q ps → q.length = n := by
      intro V
      induction V with
      | nil => intro _ h; exact absurd h (fun z => z)
      | cons v V ihV =>
        intro hV h q hq
        cases memL_app ps _ _ h with
        | inl hl =>
          obtain ⟨rest, hrest, e⟩ := memL_map (List.cons v) ps _ hl
          rw [e] at hq
          cases hq with
          | inl eq => rw [eq]; exact hV v (Or.inl rfl)
          | inr hq' => exact ih rest hrest q hq'
        | inr hr => exact ihV (fun w hw => hV w (Or.inr hw)) hr q hq
    exact key (bools n) (mem_bools_len n) hps q hq

/-- **Sums over link fields of functions of the plaquette field are sums over plaquette fields.** -/
theorem links_to_plaquettes (ny nx : Nat) (c : List Bool) (hc : c.length = ny) (F : List (List Bool) → R) :
    sumK K (fun vs => F (plaqL c vs)) (LinkIntegralZN.cfgs (bools ny) nx)
      = sumK K F (LinkIntegralZN.cfgs (bools ny) nx) := by
  rw [← change_of_vars K ny nx c hc (fun vs => F (plaqL c vs))]
  exact sumK_ext_mem K _ _ _ (fun ps hps => by
    show F (plaqL c (linksL c ps)) = F ps
    rw [plaq_links_L ny ps c hc (mem_cfgs_len ny nx ps hps)])

/-- Columns of per-row weights: the product over a plaquette field. -/
def prodField (fss : List (List (Bool → R))) : List (List Bool) → R :=
  LinkIntegralZN.prodF K (fss.map (fun fs => LinkIntegral.prodF K fs))

def prodCells : List (List (Bool → R)) → R
  | [] => K.one
  | fs :: fss => K.mul (LinkIntegral.prodSum K fs) (prodCells fss)

theorem len_map3 {A B : Type} (g : A → B) : ∀ l : List A, (l.map g).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_map3 g l)

theorem prodSum_cols (ny : Nat) : ∀ fss : List (List (Bool → R)), (∀ fs, memL fs fss → fs.length = ny) →
    LinkIntegralZN.prodSum K (bools ny) (fss.map (fun fs => LinkIntegral.prodF K fs)) = prodCells K fss
  | [], _ => rfl
  | fs :: fss, h => by
    show K.mul (sumK K (LinkIntegral.prodF K fs) (bools ny)) (LinkIntegralZN.prodSum K (bools ny) (fss.map _))
      = K.mul (LinkIntegral.prodSum K fs) (prodCells K fss)
    rw [← h fs (Or.inl rfl), LinkIntegral.sum_prod_factor, h fs (Or.inl rfl),
      prodSum_cols ny fss (fun g hg => h g (Or.inr hg))]

/-- **The 2D lattice gauge field, composed.** On nx columns of ny plaquettes, with the first link column
    fixed, the sum over all link fields of a product of per-plaquette weights of the plaquette field is the
    product over plaquettes of (weight(true) + weight(false)). With weights E_u (and E_u·(±1) inside a
    Wilson loop A) this is Σ_links e^{β Σ U_p} W(A) = Π_A (E₊ − E₋) Π_rest (E₊ + E₋): ⟨W(A)⟩ = tanh(β)^|A|. -/
theorem two_d_factor (ny : Nat) (c : List Bool) (hc : c.length = ny) (fss : List (List (Bool → R)))
    (hrows : ∀ fs, memL fs fss → fs.length = ny) :
    sumK K (fun vs => prodField K fss (plaqL c vs)) (LinkIntegralZN.cfgs (bools ny) fss.length) = prodCells K fss := by
  rw [links_to_plaquettes K ny fss.length c hc (prodField K fss)]
  show sumK K (LinkIntegralZN.prodF K (fss.map (fun fs => LinkIntegral.prodF K fs))) (LinkIntegralZN.cfgs (bools ny) fss.length) = _
  rw [← len_map3 (fun fs => LinkIntegral.prodF K fs) fss, LinkIntegralZN.sum_prod_factor, prodSum_cols K ny fss hrows]

end ChangeVar2D

#print axioms ChangeVar2D.sum_app'
#print axioms ChangeVar2D.sum_map'
#print axioms ChangeVar2D.sum_xor
#print axioms ChangeVar2D.len_zx
#print axioms ChangeVar2D.memL_app
#print axioms ChangeVar2D.memL_map
#print axioms ChangeVar2D.mem_bools_len
#print axioms ChangeVar2D.sumK_ext_mem
#print axioms ChangeVar2D.change_of_vars
#print axioms ChangeVar2D.bx_inv
#print axioms ChangeVar2D.zx_inv
#print axioms ChangeVar2D.plaq_links_L
#print axioms ChangeVar2D.mem_cfgs_len
#print axioms ChangeVar2D.links_to_plaquettes
#print axioms ChangeVar2D.len_map3
#print axioms ChangeVar2D.prodSum_cols
#print axioms ChangeVar2D.two_d_factor
