/-
  ym/ZdDegree — T45, cycle 79 (Lad4 step 3): the degree hypothesis holds on Z^d with Dg = 4·(2d) = 8d.

  LL: a duplicate-free list of links (the links of the region); a plaquette p becomes the link-incidence vector
  vec p = (1 if l ∈ p else 0)_{l ∈ LL}; a duplicate-free list Pn of valid plaquettes gives P = Pn.map vec.
    nth_vec          (vec p)_i = [LL_i ∈ p]
    supp_le4         a plaquette has at most 4 links
    linkdeg_vec      every link lies in at most 2d of the vectors
    deg_Zd           |{q ∈ P : q touches vec p}| ≤ 8d        — the hypothesis hdeg of AreaUpper, Gap, AreaG, GapG,
                                                               AreaH, GapH, for every finite subset of Z^d

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.ZdLinks

namespace ZdDegree

open YMChain Closure Factor InjCount ZdLinks Degree

def vec (LL : List Lk) (p : Pq) : List Nat := LL.map (fun l => if linkIn l p = true then 1 else 0)

theorem nthN_vec (p : Pq) : ∀ (LL : List Lk) (i : Nat), nzb (nthN (vec LL p) i) = (match Indep.getO LL i with
    | some l => linkIn l p | none => false)
  | [], _ => rfl
  | l :: LL, 0 => by
    show nzb (if linkIn l p = true then 1 else 0) = linkIn l p
    cases linkIn l p <;> rfl
  | _ :: LL, i + 1 => nthN_vec p LL i

def slot (p : Pq) (l : Lk) : Nat :=
  if l = (p.1, p.2.1) then 0 else if l = (shf p.1 p.2.1, p.2.2) then 1 else if l = (shf p.1 p.2.2, p.2.1) then 2 else 3

theorem slot_inj (p : Pq) (l l' : Lk) (h : linkIn l p = true) (h' : linkIn l' p = true) (hs : slot p l = slot p l') :
    l = l' := by
  have c := of_decide_eq_true h
  have c' := of_decide_eq_true h'
  unfold slot at hs
  by_cases e1 : l = (p.1, p.2.1)
  · by_cases f1 : l' = (p.1, p.2.1)
    · exact e1.trans f1.symm
    · rw [MaskSum.ip e1, MaskSum.ineg f1] at hs
      by_cases f2 : l' = (shf p.1 p.2.1, p.2.2)
      · rw [MaskSum.ip f2] at hs; exact absurd hs (by decide)
      · rw [MaskSum.ineg f2] at hs
        by_cases f3 : l' = (shf p.1 p.2.2, p.2.1)
        · rw [MaskSum.ip f3] at hs; exact absurd hs (by decide)
        · rw [MaskSum.ineg f3] at hs; exact absurd hs (by decide)
  · rw [MaskSum.ineg e1] at hs
    by_cases e2 : l = (shf p.1 p.2.1, p.2.2)
    · rw [MaskSum.ip e2] at hs
      by_cases f1 : l' = (p.1, p.2.1)
      · rw [MaskSum.ip f1] at hs; exact absurd hs (by decide)
      · rw [MaskSum.ineg f1] at hs
        by_cases f2 : l' = (shf p.1 p.2.1, p.2.2)
        · exact e2.trans f2.symm
        · rw [MaskSum.ineg f2] at hs
          by_cases f3 : l' = (shf p.1 p.2.2, p.2.1)
          · rw [MaskSum.ip f3] at hs; exact absurd hs (by decide)
          · rw [MaskSum.ineg f3] at hs; exact absurd hs (by decide)
    · rw [MaskSum.ineg e2] at hs
      by_cases e3 : l = (shf p.1 p.2.2, p.2.1)
      · rw [MaskSum.ip e3] at hs
        by_cases f1 : l' = (p.1, p.2.1)
        · rw [MaskSum.ip f1] at hs; exact absurd hs (by decide)
        · rw [MaskSum.ineg f1] at hs
          by_cases f2 : l' = (shf p.1 p.2.1, p.2.2)
          · rw [MaskSum.ip f2] at hs; exact absurd hs (by decide)
          · rw [MaskSum.ineg f2] at hs
            by_cases f3 : l' = (shf p.1 p.2.2, p.2.1)
            · exact e3.trans f3.symm
            · rw [MaskSum.ineg f3] at hs; exact absurd hs (by decide)
      · rw [MaskSum.ineg e3] at hs
        have e4 : l = (p.1, p.2.2) := by
          rcases c with x | x | x | x
          · exact absurd x e1
          · exact absurd x e2
          · exact absurd x e3
          · exact x
        by_cases f1 : l' = (p.1, p.2.1)
        · rw [MaskSum.ip f1] at hs; exact absurd hs (by decide)
        · rw [MaskSum.ineg f1] at hs
          by_cases f2 : l' = (shf p.1 p.2.1, p.2.2)
          · rw [MaskSum.ip f2] at hs; exact absurd hs (by decide)
          · rw [MaskSum.ineg f2] at hs
            by_cases f3 : l' = (shf p.1 p.2.2, p.2.1)
            · rw [MaskSum.ip f3] at hs; exact absurd hs (by decide)
            · have f4 : l' = (p.1, p.2.2) := by
                rcases c' with x | x | x | x
                · exact absurd x f1
                · exact absurd x f2
                · exact absurd x f3
                · exact x
              exact e4.trans f4.symm

theorem slot_mem (p : Pq) (l : Lk) : memL (slot p l) [0, 1, 2, 3] := by
  unfold slot
  by_cases e1 : l = (p.1, p.2.1)
  · rw [MaskSum.ip e1]; exact Or.inl rfl
  · rw [MaskSum.ineg e1]
    by_cases e2 : l = (shf p.1 p.2.1, p.2.2)
    · rw [MaskSum.ip e2]; exact Or.inr (Or.inl rfl)
    · rw [MaskSum.ineg e2]
      by_cases e3 : l = (shf p.1 p.2.2, p.2.1)
      · rw [MaskSum.ip e3]; exact Or.inr (Or.inr (Or.inl rfl))
      · rw [MaskSum.ineg e3]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))

theorem cnt_map_eq {α : Type} (f g : α → Bool) (h : ∀ a, f a = g a) : ∀ l : List α, cnt (l.map f) = cnt (l.map g)
  | [] => rfl
  | a :: l => by
    show cnt (f a :: l.map f) = cnt (g a :: l.map g)
    have ih := cnt_map_eq f g h l
    rw [h a]
    cases g a
    · exact ih
    · exact congrArg Nat.succ ih

theorem map_map_g {α β γ : Type} (f : α → β) (g : β → γ) : ∀ l : List α, (l.map f).map g = l.map (fun a => g (f a))
  | [] => rfl
  | a :: l => by show g (f a) :: (l.map f).map g = g (f a) :: _; rw [map_map_g f g l]

theorem cnt_false {α : Type} : ∀ l : List α, cnt (l.map (fun _ => false)) = 0
  | [] => rfl
  | _ :: l => cnt_false l

/-- **A plaquette has at most 4 links.** -/
theorem supp_le4 (LL : List Lk) (hLL : nodupL LL) (p : Pq) : cnt ((vec LL p).map nzb) ≤ 4 := by
  have e : cnt ((vec LL p).map nzb) = cnt (LL.map (fun l => linkIn l p)) := by
    unfold vec
    induction LL with
    | nil => rfl
    | cons l LL ih =>
      show cnt (nzb (if linkIn l p = true then 1 else 0) :: _) = cnt (linkIn l p :: _)
      have : nzb (if linkIn l p = true then 1 else 0) = linkIn l p := by cases linkIn l p <;> rfl
      rw [this]
      cases linkIn l p
      · exact ih hLL.2
      · exact congrArg Nat.succ (ih hLL.2)
  rw [e]
  exact count_inj (fun l => linkIn l p) (slot p) LL [0, 1, 2, 3] hLL (fun l _ _ => slot_mem p l)
    (fun l l' _ _ h h' hs => slot_inj p l l' h h' hs)

/-- **Every link lies in at most 2d plaquette vectors.** -/
theorem linkdeg_vec (d : Nat) (LL : List Lk) (Pn : List Pq) (hnd : nodupL Pn) (hv : ∀ p, memL p Pn → valid d p) (i : Nat) :
    linkdeg (Pn.map (vec LL)) i ≤ 2 * d := by
  unfold linkdeg
  rw [map_map_g]
  rw [cnt_map_eq _ (fun p => match Indep.getO LL i with | some l => linkIn l p | none => false) (fun p => nthN_vec p LL i)]
  cases Indep.getO LL i with
  | none =>
    show cnt (Pn.map (fun _ => false)) ≤ 2 * d
    rw [cnt_false Pn]; exact Nat.zero_le _
  | some l => exact linkdeg_Zd d l Pn hnd hv

/-- **The degree hypothesis on Z^d: Dg = 4·(2d) = 8d.** -/
theorem deg_Zd (d : Nat) (LL : List Lk) (hLL : nodupL LL) (Pn : List Pq) (hnd : nodupL Pn)
    (hv : ∀ p, memL p Pn → valid d p) (p : Pq) :
    cnt ((Pn.map (vec LL)).map (fun q => touch q (vec LL p))) ≤ 4 * (2 * d) := by
  refine Nat.le_trans (deg_bound _ _) (Nat.le_trans (deg_uniform _ (2 * d) (linkdeg_vec d LL Pn hnd hv) 0 _) ?_)
  exact Nat.mul_le_mul_right (2 * d) (supp_le4 LL hLL p)

end ZdDegree

#print axioms ZdDegree.supp_le4
#print axioms ZdDegree.linkdeg_vec
#print axioms ZdDegree.deg_Zd
