/-
  lang/ElemList — the elements of K[y]/(h ++ [1]) as an explicit list (LGL P2d-0, T4, Tr23d-2c).
  For a commutative ring K with zero test and a complete list E of its elements without repetition, the classes of
  the coefficient vectors of length |h| form a complete list of the elements of K[y]/(h ++ [1]) without repetition:
      ∃ L, |L| = |E|^|h|,  Dist L,  ∀ x, x ∈ L.                                                   (all_elems)
  For K = ℤ/ℓ this gives |𝔽_ℓ[y]/(h̄)| = ℓ^d (all_elems_Zp).
    cat, vecs           concatenation; the vectors of length n over E
    len_app, len_cat, len_vecs, mem_app_l, mem_app_r, mem_app_or, mem_cat, mem_cat_ex, mem_vecs, mem_len,
    dist_app, dist_catmap, dist_vecs, dist_map_on
    padTo, len_pad, ext_pad, ext_len_eq, qv, qv_val, qv_inj, all_mem, all_elems, len_allZp, all_elems_Zp
  Lean 4 core plus lang/FpFermat; proofs by hand, no axioms.
-/
import lang.FpFermat

namespace ElemList

open DetChain
open LibPoly (Dist)
open Found.Mot57 (coef Ext)
open Found.Mot60 (ZTest PolT mk mk_eq mk_val ext_mk)

/-! ### lists -/

def cat {β : Type} : List (List β) → List β
  | [] => []
  | l :: ls => l ++ cat ls

/-- the vectors of length n with entries in E. -/
def vecs {α : Type} (E : List α) : Nat → List (List α)
  | 0 => [[]]
  | n + 1 => cat (E.map (fun c => (vecs E n).map (fun v => c :: v)))

theorem len_app {β : Type} : ∀ a b : List β, (a ++ b).length = a.length + b.length
  | [], b => (UnramGal.zero_add' b.length).symm
  | _ :: a, b => (congrArg Nat.succ (len_app a b)).trans (UnramGal.succ_add' a.length b.length).symm

theorem len_cat {β : Type} (m : Nat) : ∀ ls : List (List β), (∀ l, l ∈ ls → l.length = m) →
    (cat ls).length = m * ls.length
  | [], _ => rfl
  | l :: ls, h => by
    show (l ++ cat ls).length = m * ls.length + m
    rw [len_app, h l (List.Mem.head _), len_cat m ls (fun l' hl' => h l' (List.Mem.tail _ hl'))]
    exact FrobPeriod.add_comm' m (m * ls.length)

theorem len_vecs {α : Type} (E : List α) : ∀ n, (vecs E n).length = E.length ^ n
  | 0 => rfl
  | n + 1 => by
    show (cat (E.map (fun c => (vecs E n).map (fun v => c :: v)))).length = E.length ^ n * E.length
    rw [len_cat (E.length ^ n) _ (fun l hl =>
      match FixFp.mem_map_ex _ l E hl with
      | ⟨_, _, e⟩ => (congrArg List.length e).trans ((FixFp.len_map _ _).trans (len_vecs E n))), FixFp.len_map]

theorem mem_app_l {β : Type} (x : β) (b : List β) : ∀ a : List β, x ∈ a → x ∈ a ++ b
  | [], h => (IrrProd.nil_false x h).elim
  | y :: a, h => by
    have h' : List.Mem x (y :: a) := h
    cases h' with
    | head => exact List.Mem.head _
    | tail _ h2 => exact List.Mem.tail _ (mem_app_l x b a h2)

theorem mem_app_r {β : Type} (x : β) (b : List β) (hb : x ∈ b) : ∀ a : List β, x ∈ a ++ b
  | [] => hb
  | _ :: a => List.Mem.tail _ (mem_app_r x b hb a)

theorem mem_app_or {β : Type} (x : β) (b : List β) : ∀ a : List β, x ∈ a ++ b → x ∈ a ∨ x ∈ b
  | [], h => Or.inr h
  | y :: a, h => by
    have h' : List.Mem x (y :: (a ++ b)) := h
    cases h' with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ h2 =>
      cases mem_app_or x b a h2 with
      | inl h3 => exact Or.inl (List.Mem.tail _ h3)
      | inr h3 => exact Or.inr h3

theorem mem_cat {β : Type} (x : β) (l : List β) (hx : x ∈ l) : ∀ ls : List (List β), l ∈ ls → x ∈ cat ls
  | [], h => (IrrProd.nil_false l h).elim
  | l' :: ls, h => by
    have h' : List.Mem l (l' :: ls) := h
    cases h' with
    | head => exact mem_app_l x (cat ls) l hx
    | tail _ h2 => exact mem_app_r x (cat ls) (mem_cat x l hx ls h2) l'

theorem mem_cat_ex {β : Type} (x : β) : ∀ ls : List (List β), x ∈ cat ls → Exists fun l => l ∈ ls ∧ x ∈ l
  | [], h => (IrrProd.nil_false x h).elim
  | l :: ls, h =>
    match mem_app_or x (cat ls) l h with
    | Or.inl h2 => Exists.intro l (And.intro (List.Mem.head _) h2)
    | Or.inr h2 =>
      match mem_cat_ex x ls h2 with
      | ⟨l', hl', hx⟩ => Exists.intro l' (And.intro (List.Mem.tail _ hl') hx)

theorem mem_vecs {α : Type} (E : List α) (hE : ∀ x, x ∈ E) : ∀ v : List α, v ∈ vecs E v.length
  | [] => List.Mem.head _
  | c :: v =>
    mem_cat (c :: v) ((vecs E v.length).map (fun w => c :: w))
      (FinFac.mem_map_of (fun w => c :: w) v _ (mem_vecs E hE v))
      (E.map (fun c' => (vecs E v.length).map (fun w => c' :: w)))
      (FinFac.mem_map_of (fun c' => (vecs E v.length).map (fun w => c' :: w)) c E (hE c))

theorem mem_len {α : Type} (E : List α) : ∀ n v, v ∈ vecs E n → v.length = n
  | 0, v, h => by
    have h' : List.Mem v [[]] := h
    cases h' with
    | head => rfl
    | tail _ h2 => exact (IrrProd.nil_false v h2).elim
  | n + 1, v, h => by
    obtain ⟨l, hl, hv⟩ := mem_cat_ex v _ h
    obtain ⟨c, _, e⟩ := FixFp.mem_map_ex _ l E hl
    rw [e] at hv
    obtain ⟨w, hw, e2⟩ := FixFp.mem_map_ex _ v _ hv
    rw [e2]
    exact congrArg Nat.succ (mem_len E n w hw)

theorem dist_app {β : Type} (b : List β) (hb : Dist b) : ∀ a : List β, Dist a →
    (∀ x, x ∈ a → ∀ y, y ∈ b → x ≠ y) → Dist (a ++ b)
  | [], _, _ => hb
  | x :: a, ha, hx => And.intro (fun y hy => by
      cases mem_app_or y b a hy with
      | inl h1 => exact ha.1 y h1
      | inr h2 => exact fun e => hx x (List.Mem.head _) y h2 e.symm)
    (dist_app b hb a ha.2 (fun x' hx' y hy => hx x' (List.Mem.tail _ hx') y hy))

theorem dist_catmap {α : Type} (V : List (List α)) (hV : Dist V) : ∀ E' : List α, Dist E' →
    Dist (cat (E'.map (fun c => V.map (fun v => c :: v))))
  | [], _ => trivial
  | c :: E', hd => by
    show Dist (V.map (fun v => c :: v) ++ cat (E'.map (fun c => V.map (fun v => c :: v))))
    apply dist_app _ (dist_catmap V hV E' hd.2) _
      (FixFp.dist_map (fun v => c :: v) (fun a b hab e => hab (List.cons.inj e).2) V hV)
    intro x hx y hy e
    obtain ⟨v, _, ev⟩ := FixFp.mem_map_ex _ x V hx
    obtain ⟨l, hl, hyl⟩ := mem_cat_ex y _ hy
    obtain ⟨c', hc', el⟩ := FixFp.mem_map_ex _ l E' hl
    rw [el] at hyl
    obtain ⟨w, _, ew⟩ := FixFp.mem_map_ex _ y V hyl
    rw [ev, ew] at e
    exact hd.1 c' hc' (List.cons.inj e).1.symm

theorem dist_vecs {α : Type} (E : List α) (hE : Dist E) : ∀ n, Dist (vecs E n)
  | 0 => And.intro (fun b hb => (IrrProd.nil_false b hb).elim) trivial
  | n + 1 => dist_catmap (vecs E n) (dist_vecs E hE n) E hE

theorem dist_map_on {α β : Type} (f : α → β) : ∀ l : List α, Dist l →
    (∀ a, a ∈ l → ∀ b, b ∈ l → a ≠ b → f a ≠ f b) → Dist (l.map f)
  | [], _, _ => trivial
  | a :: l, hd, hf => And.intro (fun y hy => by
      obtain ⟨b, hb, e⟩ := FixFp.mem_map_ex f y l hy
      rw [e]
      exact hf b (List.Mem.tail _ hb) a (List.Mem.head _) (hd.1 b hb))
    (dist_map_on f l hd.2 (fun a' ha' b' hb' => hf a' (List.Mem.tail _ ha') b' (List.Mem.tail _ hb')))

/-! ### the quotient ring -/

section
variable {R : Type} (K : CRing R) (Z : ZTest K) (h : List R)

/-- pad (or cut) to length n with z. -/
def padTo (z : R) : Nat → List R → List R
  | 0, _ => []
  | n + 1, [] => z :: padTo z n []
  | n + 1, c :: l => c :: padTo z n l

theorem len_pad (z : R) : ∀ n l, (padTo z n l).length = n
  | 0, _ => rfl
  | n + 1, [] => congrArg Nat.succ (len_pad z n [])
  | n + 1, _ :: l => congrArg Nat.succ (len_pad z n l)

theorem ext_pad : ∀ n (l : List R), l.length ≤ n → Ext K (padTo K.zero n l) l
  | 0, [], _ => fun _ => rfl
  | 0, _ :: _, hl => (Nat.not_succ_le_zero _ hl).elim
  | n + 1, [], _ => fun i => by
    cases i with
    | zero => rfl
    | succ i => exact ext_pad n [] (Nat.zero_le _) i
  | n + 1, _ :: l, hl => fun i => by
    cases i with
    | zero => rfl
    | succ i => exact ext_pad n l (Nat.le_of_succ_le_succ hl) i

theorem ext_len_eq : ∀ v w : List R, v.length = w.length → Ext K v w → v = w
  | [], [], _, _ => rfl
  | [], _ :: _, hl, _ => Nat.noConfusion hl
  | _ :: _, [], hl, _ => Nat.noConfusion hl
  | c :: v, d :: w, hl, he => by
    have h0 : c = d := he 0
    have ht : v = w := ext_len_eq v w (Nat.succ.inj hl) (fun i => he (i + 1))
    rw [h0, ht]

/-- the class of a coefficient vector. -/
def qv (v : List R) : PolQuotZ.QT K Z h := PolQuotZ.qred K Z h (mk K Z v)

theorem qv_val (v : List R) (hv : v.length ≤ h.length) : (qv K Z h v).1 = mk K Z v :=
  PolQuotZ.red_short K Z h (mk K Z v) (Nat.le_trans (PolQuot.len_trim Z.isZ v) hv)

theorem qv_inj (v w : List R) (hv : v.length = h.length) (hw : w.length = h.length) (e : qv K Z h v = qv K Z h w) :
    v = w := by
  have e1 := congrArg Subtype.val e
  rw [qv_val K Z h v (Nat.le_of_eq hv), qv_val K Z h w (Nat.le_of_eq hw)] at e1
  exact ext_len_eq K v w (hv.trans hw.symm) (fun i =>
    ((ext_mk K Z v) i).symm.trans ((congrArg (fun x : PolT K Z => coef K x.1 i) e1).trans ((ext_mk K Z w) i)))

theorem all_mem (E : List R) (hE : ∀ x, x ∈ E) (x : PolQuotZ.QT K Z h) : x ∈ (vecs E h.length).map (qv K Z h) := by
  have hl : x.1.1.length ≤ h.length := by
    have e := PolQuotZ.red_len K Z h x.1
    rw [x.2] at e
    exact e
  have e : qv K Z h (padTo K.zero h.length x.1.1) = x := by
    show PolQuotZ.qred K Z h (mk K Z (padTo K.zero h.length x.1.1)) = x
    rw [mk_eq K Z _ _ (ext_pad K h.length x.1.1 hl), mk_val]
    exact Subtype.ext x.2
  have hm : padTo K.zero h.length x.1.1 ∈ vecs E h.length := by
    have e2 := mem_vecs E hE (padTo K.zero h.length x.1.1)
    rw [len_pad] at e2
    exact e2
  rw [← e]
  exact FinFac.mem_map_of (qv K Z h) _ _ hm

/-- **the elements of K[y]/(h ++ [1]) as a list**: |E|^|h| classes, distinct, every element listed. -/
theorem all_elems (E : List R) (hE : ∀ x, x ∈ E) (hD : Dist E) :
    Exists fun L : List (PolQuotZ.QT K Z h) => L.length = E.length ^ h.length ∧ Dist L ∧ ∀ x, x ∈ L :=
  Exists.intro ((vecs E h.length).map (qv K Z h))
    (And.intro ((FixFp.len_map _ _).trans (len_vecs E h.length))
      (And.intro (dist_map_on (qv K Z h) _ (dist_vecs E hD h.length) (fun a ha b hb hab e =>
          hab (qv_inj K Z h a b (mem_len E _ a ha) (mem_len E _ b hb) e)))
        (fun x => all_mem K Z h E hE x)))

end

theorem len_allZp (m : Nat) : (FinFac.allZp m).length = m + 1 :=
  (FixFp.len_map _ _).trans (RatGood.natL_len (m + 1))

/-- **|𝔽_ℓ[y]/(h̄)| = ℓ^d**: the elements of (ℤ/ℓ)[y]/(h ++ [1]) as a list of length ℓ^|h|. -/
theorem all_elems_Zp (j : Nat) (h : List (ZMod.Zp (j + 1))) :
    Exists fun L : List (PolQuotZ.QT (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h) =>
      L.length = (j + 1 + 1) ^ h.length ∧ Dist L ∧ ∀ x, x ∈ L := by
  have e := all_elems (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) h (FinFac.allZp (j + 1)) (FinFac.mem_allZp (j + 1))
    (FixFp.dist_allZp (j + 1))
  rw [len_allZp] at e
  exact e

end ElemList

#print axioms ElemList.cat
#print axioms ElemList.vecs
#print axioms ElemList.len_app
#print axioms ElemList.len_cat
#print axioms ElemList.len_vecs
#print axioms ElemList.mem_app_l
#print axioms ElemList.mem_app_r
#print axioms ElemList.mem_app_or
#print axioms ElemList.mem_cat
#print axioms ElemList.mem_cat_ex
#print axioms ElemList.mem_vecs
#print axioms ElemList.mem_len
#print axioms ElemList.dist_app
#print axioms ElemList.dist_catmap
#print axioms ElemList.dist_vecs
#print axioms ElemList.dist_map_on
#print axioms ElemList.padTo
#print axioms ElemList.len_pad
#print axioms ElemList.ext_pad
#print axioms ElemList.ext_len_eq
#print axioms ElemList.qv
#print axioms ElemList.qv_val
#print axioms ElemList.qv_inj
#print axioms ElemList.all_mem
#print axioms ElemList.all_elems
#print axioms ElemList.len_allZp
#print axioms ElemList.all_elems_Zp
