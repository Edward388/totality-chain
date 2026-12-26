/-
  ym/TorusComb — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 2): the holonomies of a configuration with small
  plaquettes on the four-dimensional torus are nearly constant and nearly commute.
  U is periodic with the period L in each of the four directions, read on the lattice points with natural coordinates, g is the comb gauge
  of ym/CombGauge, and H μ z = g(z + L e_μ) g(z)* is the holonomy of the direction μ seen from z.
    Fu q n s    q is a product of at most n unit quaternions, each of defect at most s;  fu_df: then |q − 1|² ≤ n² s
    growU, vlk  the links in the comb gauge are such products, n = j + k + l
    hol_step    H μ (z + e_ν) = V(z + L e_μ, ν)* H μ z V(z, ν), so H μ changes by 2 n factors in one step
    hol_com     **the commutator of H μ and H ν is a product of 4 L n factors** when the links on the paths used are products of n factors
    torus_com   **if every plaquette has defect at most s, then |H μ H ν (H ν H μ)* − 1|² ≤ (8 L²)² s** for the holonomies at 0
  So the four holonomies commute up to 8 L² √s: this is the distance to the flat directions, with its dependence on the side of the box.
  Over every ordered commutative ring, no division.  Lean 4 core only, no axioms.
-/
import ym.CombGauge

namespace TorusComb

open YMChain QBinom UVRec TwistGap SheetSum RectStokes CombGauge
open SU2Char (cN cN_add)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-! ## products of few unit quaternions of small defect -/

def Fu (q : H4 R) (n : Nat) (s : R) : Prop := ∃ l : List (H4 R), (∀ x, x ∈ l → qn K x = K.one ∧ O.le (df K x) s) ∧ l.length ≤ n ∧ prd K l = q

variable (s : R)

theorem fu_nil : Fu K O (qo K) 0 s := ⟨[], (fun _ h => nomatch h), Nat.le_refl 0, rfl⟩

theorem fu_one (q : H4 R) (h : qn K q = K.one) (hs : O.le (df K q) s) : Fu K O q 1 s := ⟨[q], (fun x hx => by
  cases hx with
  | head => exact ⟨h, hs⟩
  | tail _ h' => exact nomatch h'), Nat.le_refl 1, one_qm K q⟩

theorem fu_mono (q : H4 R) (n m : Nat) (h : Fu K O q n s) (hm : n ≤ m) : Fu K O q m s := by
  obtain ⟨l, a, b, c⟩ := h
  exact ⟨l, a, Nat.le_trans b hm, c⟩

theorem mem_ap {A : Type} (x : A) (l : List A) : ∀ l' : List A, x ∈ l' ++ l → x ∈ l' ∨ x ∈ l
  | [], h => Or.inr h
  | y :: l', h => by
    cases h with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ h' =>
      cases mem_ap x l l' h' with
      | inl a => exact Or.inl (List.Mem.tail _ a)
      | inr a => exact Or.inr a

theorem fu_mul (q q' : H4 R) (n n' : Nat) (h : Fu K O q n s) (h' : Fu K O q' n' s) : Fu K O (qm K q q') (n + n') s := by
  obtain ⟨l, hu, hn, hp⟩ := h
  obtain ⟨l', hu', hn', hp'⟩ := h'
  refine ⟨l' ++ l, fun x hx => ?_, by rw [len_app]; exact Nat.add_le_add hn hn', by rw [prd_app, hp, hp']⟩
  cases mem_ap x l l' hx with
  | inl a => exact hu' x a
  | inr a => exact hu x a

theorem fu_un (q : H4 R) (n : Nat) (h : Fu K O q n s) : qn K q = K.one := by
  obtain ⟨l, hu, _, hp⟩ := h
  rw [← hp]
  exact prd_unit K l (fun x hx => (hu x hx).1)

/-- conjugates -/
theorem fu_cjl (g : H4 R) (hg : qn K g = K.one) : ∀ l : List (H4 R), (∀ x, x ∈ l → qn K x = K.one ∧ O.le (df K x) s) → Fu K O (cj K g (prd K l)) l.length s
  | [], _ => by
    have e : cj K g (qo K) = qo K := by
      unfold cj
      rw [qm_one, inv_r K g hg]
    show Fu K O (cj K g (qo K)) 0 s
    rw [e]
    exact fu_nil K O s
  | y :: l, h => by
    have i := fu_cjl g hg l (fun x hx => h x (List.Mem.tail _ hx))
    have y1 := h y (List.Mem.head _)
    have o := fu_one K O s (cj K g y) (cj_un K g y hg y1.1) (by
      rw [show df K (cj K g y) = df K y from df_conj K g y hg]
      exact y1.2)
    have m := fu_mul K O s _ _ _ _ i o
    rw [cj_mul K g _ _ hg] at m
    exact m

theorem fu_cj (g q : H4 R) (n : Nat) (hg : qn K g = K.one) (h : Fu K O q n s) : Fu K O (cj K g q) n s := by
  obtain ⟨l, hu, hn, hp⟩ := h
  have r := fu_cjl K O s g hg l hu
  rw [hp] at r
  exact fu_mono K O s _ _ _ r hn

theorem df_qc (q : H4 R) : df K (qc K q) = df K q := by
  cases q with | mk a v =>
  cases v
  dsimp only [df, dl, qa, qg, qo, qc, qn, nr, dot, ad, ng]
  lib_ring

/-- inverses -/
theorem fu_inv (q : H4 R) (n : Nat) (h : Fu K O q n s) : Fu K O (qc K q) n s := by
  obtain ⟨l, hu, hn, hp⟩ := h
  have r : ∀ l : List (H4 R), (∀ x, x ∈ l → qn K x = K.one ∧ O.le (df K x) s) → Fu K O (qc K (prd K l)) l.length s := fun l => by
    induction l with
    | nil =>
      intro _
      have e : qc K (qo K) = qo K := by
        apply h4_ext <;>
        · first
          | rfl
          | (dsimp only [qc, qo, ng]
             lib_ring)
      show Fu K O (qc K (qo K)) 0 s
      rw [e]
      exact fu_nil K O s
    | cons y l ih =>
      intro h
      have i := ih (fun x hx => h x (List.Mem.tail _ hx))
      have y1 := h y (List.Mem.head _)
      have o := fu_one K O s (qc K y) (by rw [qn_qc]; exact y1.1) (by rw [df_qc]; exact y1.2)
      have m := fu_mul K O s _ _ _ _ o i
      rw [← qc_qm, Nat.add_comm] at m
      exact m
  have a := r l hu
  rw [hp] at a
  exact fu_mono K O s _ _ _ a hn

theorem sdf_le : ∀ l : List (H4 R), (∀ x, x ∈ l → qn K x = K.one ∧ O.le (df K x) s) → O.le (sdf K l) (K.mul (cN K l.length) s)
  | [], _ => of_cert K O _ _ _ (O.le_refl K.zero) (by
    show K.add (K.mul K.zero s) (K.neg K.zero) = K.zero
    lib_ring)
  | y :: l, h => by
    have a := nn_add K O _ _ (to_sub K O _ _ (h y (List.Mem.head _)).2) (to_sub K O _ _ (sdf_le l (fun x hx => h x (List.Mem.tail _ hx))))
    show O.le (K.add (sdf K l) (df K y)) (K.mul (cN K (l.length + 1)) s)
    rw [cN_add K l.length 1, show cN K 1 = K.one from SU2CharExp.cN_one K]
    exact of_cert K O _ _ _ a (by lib_ring)

/-- **the defect of such a product** -/
theorem fu_df (h1 : O.le K.zero K.one) (s0 : O.le K.zero s) (q : H4 R) (n : Nat) (h : Fu K O q n s) : O.le (df K q) (K.mul (cN K (n * n)) s) := by
  obtain ⟨l, hu, hn, hp⟩ := h
  have a := sheet K O l (fun x hx => (hu x hx).1)
  rw [hp] at a
  have b := O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 l.length) (to_sub K O _ _ (sdf_le K O s l hu))
  have c := O.mul_nonneg _ _ (to_sub K O _ _ (SU2CharExp.cN_mono K O h1 _ _ (Nat.mul_le_mul hn hn))) s0
  rw [SU2CharExp.cN_mul K l.length] at c
  refine O.le_trans _ _ _ a (of_cert K O _ _ _ (nn_add K O _ _ b c) ?_)
  generalize cN K l.length = x
  generalize cN K (n * n) = y
  lib_ring

theorem qcc (q : H4 R) : qc K (qc K q) = q := by
  apply h4_ext <;>
  · first
    | rfl
    | (dsimp only [qc, ng]
       lib_ring)

theorem nilU (q a : H4 R) (hq : qn K (qm K q a) = K.one) : Fu K O (qm K (qm K q a) (qc K (qm K q a))) 0 s := by
  rw [inv_r K _ hq]
  exact fu_nil K O s

/-- **a strip of plaquettes** -/
theorem growU (P Q a b d : Nat → H4 R) (hP : ∀ l, P (l + 1) = qm K (P l) (a l)) (hQ : ∀ l, Q (l + 1) = qm K (Q l) (d l))
    (uP : ∀ l, qn K (P l) = K.one) (ua : ∀ l, qn K (a l) = K.one) (ub : ∀ l, qn K (b l) = K.one) (ud : ∀ l, qn K (d l) = K.one)
    (hs : ∀ l, O.le (df K (pl K (a l) (b l) (b (l + 1)) (d l))) s) (n : Nat) (h : Fu K O (qm K (qm K (P 0) (b 0)) (qc K (Q 0))) n s) :
    ∀ l, Fu K O (qm K (qm K (P l) (b l)) (qc K (Q l))) (l + n) s
  | 0 => by
    rw [Nat.zero_add]
    exact h
  | l + 1 => by
    have i := growU P Q a b d hP hQ uP ua ub ud hs n h l
    have o := fu_cj K O s (P l) _ _ (uP l) (fu_one K O s _ (pl_un K (a l) (b l) (b (l + 1)) (d l) (ua l) (ub l) (ub (l + 1)) (ud l)) (hs l))
    have m := fu_mul K O s _ _ _ _ o i
    rw [← step K (P l) (Q l) (a l) (b l) (b (l + 1)) (d l) (uP l) (ub l), ← hP, ← hQ] at m
    rw [show l + 1 + n = 1 + (l + n) by lib_nat]
    exact m

/-! ## holonomies on any set of points -/

section
variable {A : Type} (P : A → H4 R) (U : A → Nat → H4 R) (sh : A → Nat → A) (T : Nat → A → A)

/-- the link in the gauge P -/
def V (z : A) (μ : Nat) : H4 R := qm K (qm K (P z) (U z μ)) (qc K (P (sh z μ)))
def hol (μ : Nat) (z : A) : H4 R := qm K (P (T μ z)) (qc K (P z))

variable (uP : ∀ z, qn K (P z) = K.one) (uU : ∀ z μ, qn K (U z μ) = K.one)
include uP

theorem hol_un (μ : Nat) (z : A) : qn K (hol K P T μ z) = K.one := un_mul K _ _ (uP _) (by rw [qn_qc]; exact uP z)

include uU in
/-- **one step** -/
theorem hol_step (μ ν : Nat) (z : A) (per : U (T μ z) ν = U z ν) (cm : T μ (sh z ν) = sh (T μ z) ν) (n : Nat)
    (h1 : Fu K O (V K P U sh z ν) n s) (h2 : Fu K O (V K P U sh (T μ z) ν) n s) : Fu K O (qm K (hol K P T μ (sh z ν)) (qc K (hol K P T μ z))) (n + n) s := by
  have m := fu_mul K O s _ _ _ _ (fu_inv K O s _ _ h2) (fu_cj K O s (hol K P T μ z) _ _ (hol_un K P T uP μ z) h1)
  have e : qm K (qc K (V K P U sh (T μ z) ν)) (cj K (hol K P T μ z) (V K P U sh z ν)) = qm K (hol K P T μ (sh z ν)) (qc K (hol K P T μ z)) := by
    unfold cj V hol
    rw [per, cm]
    have cc := qcc K
    repeat rw [qc_qm]
    repeat rw [cc]
    repeat rw [qm_assoc]
    rw [can K (P (T μ z)) _ (uP _), can K (P z) _ (uP _), can K (U z ν) _ (uU _ _)]
  rw [e] at m
  exact m

/-- m steps -/
def it (ν : Nat) (z : A) : Nat → A
  | 0 => z
  | m + 1 => sh (it ν z m) ν

include uU in
theorem hol_it (μ ν : Nat) (z : A) (per : ∀ z, U (T μ z) ν = U z ν) (cm : ∀ z, T μ (sh z ν) = sh (T μ z) ν) (n : Nat) : ∀ m,
    (∀ i, i < m → Fu K O (V K P U sh (it sh ν z i) ν) n s ∧ Fu K O (V K P U sh (T μ (it sh ν z i)) ν) n s) →
    Fu K O (qm K (hol K P T μ (it sh ν z m)) (qc K (hol K P T μ z))) (m * (n + n)) s
  | 0, _ => by
    show Fu K O (qm K (hol K P T μ z) (qc K (hol K P T μ z))) _ s
    rw [inv_r K _ (hol_un K P T uP μ z), Nat.zero_mul]
    exact fu_nil K O s
  | m + 1, h => by
    have i := hol_it μ ν z per cm n m (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have o := hol_step K O s P U sh T uP uU μ ν (it sh ν z m) (per _) (cm _) n (h m (Nat.lt_succ_self m)).1 (h m (Nat.lt_succ_self m)).2
    have t := fu_mul K O s _ _ _ _ o i
    rw [qm_assoc, can K _ _ (hol_un K P T uP μ _)] at t
    rw [show (m + 1) * (n + n) = n + n + m * (n + n) by lib_nat]
    exact t

include uU in
/-- **the commutator of two holonomies** -/
theorem hol_com (L μ ν : Nat) (z : A) (hT : ∀ ρ z, T ρ z = it sh ρ z L) (TT : T μ (T ν z) = T ν (T μ z)) (p1 : ∀ z, U (T μ z) ν = U z ν) (p2 : ∀ z, U (T ν z) μ = U z μ)
    (c1 : ∀ z, T μ (sh z ν) = sh (T μ z) ν) (c2 : ∀ z, T ν (sh z μ) = sh (T ν z) μ) (n : Nat)
    (h1 : ∀ i, i < L → Fu K O (V K P U sh (it sh ν z i) ν) n s ∧ Fu K O (V K P U sh (T μ (it sh ν z i)) ν) n s)
    (h2 : ∀ i, i < L → Fu K O (V K P U sh (it sh μ z i) μ) n s ∧ Fu K O (V K P U sh (T ν (it sh μ z i)) μ) n s) :
    Fu K O (qm K (qm K (hol K P T μ z) (hol K P T ν z)) (qc K (qm K (hol K P T ν z) (hol K P T μ z)))) (L * (n + n) + L * (n + n)) s := by
  have a := hol_it K O s P U sh T uP uU μ ν z p1 c1 n L h1
  have b := hol_it K O s P U sh T uP uU ν μ z p2 c2 n L h2
  rw [← hT] at a b
  have m := fu_mul K O s _ _ _ _ (fu_inv K O s _ _ a) b
  have cc := qcc K
  -- both products of holonomies are g(z + L e_μ + L e_ν) g(z)*
  have e1 : qm K (hol K P T μ (T ν z)) (hol K P T ν z) = qm K (P (T μ (T ν z))) (qc K (P z)) := by
    unfold hol
    rw [qm_assoc, can K _ _ (uP _)]
  have e2 : qm K (hol K P T ν (T μ z)) (hol K P T μ z) = qm K (P (T μ (T ν z))) (qc K (P z)) := by
    unfold hol
    rw [qm_assoc, can K _ _ (uP _), TT]
  have u1 := hol_un K P T uP μ z
  have u2 := hol_un K P T uP ν z
  have w := e2.trans e1.symm
  generalize hol K P T μ (T ν z) = a' at m w
  have ua : qn K a' = K.one := by
    have q := congrArg (qn K) w
    rw [qn_mul, qn_mul, u1, u2, hol_un K P T uP ν (T μ z)] at q
    rw [← K.one_mul (qn K a'), K.mul_comm]
    exact q.symm.trans (K.one_mul _)
  generalize hol K P T ν (T μ z) = b' at m w
  generalize hol K P T μ z = x at m w u1 ⊢
  generalize hol K P T ν z = y at m w u2 ⊢
  have e : qm K (qc K (qm K a' (qc K x))) (qm K b' (qc K y)) = qm K (qm K x y) (qc K (qm K y x)) := by
    have k : b' = qm K (qm K a' y) (qc K x) := by
      rw [← w, qm_assoc, inv_r K x u1, qm_one]
    rw [k, qc_qm, qc_qm, cc]
    repeat rw [qm_assoc]
    rw [can K a' _ ua]
  rw [e] at m
  exact m

end

/-! ## the lattice -/

section
variable (U : Nat → Nat → Nat → Nat → Nat → H4 R)

abbrev Pt := Nat × Nat × Nat × Nat

def sft (m : Nat) (z : Pt) : Nat → Pt
  | 0 => (z.1 + m, z.2.1, z.2.2.1, z.2.2.2)
  | 1 => (z.1, z.2.1 + m, z.2.2.1, z.2.2.2)
  | 2 => (z.1, z.2.1, z.2.2.1 + m, z.2.2.2)
  | _ + 3 => (z.1, z.2.1, z.2.2.1, z.2.2.2 + m)

def dr : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | _ + 3 => 3

def Pc (z : Pt) : H4 R := p3 K U z.1 z.2.1 z.2.2.1 z.2.2.2
def Uc (z : Pt) (μ : Nat) : H4 R := U z.1 z.2.1 z.2.2.1 z.2.2.2 (dr μ)

theorem sft_com (m n : Nat) (z : Pt) : ∀ μ ν, sft m (sft n z ν) μ = sft n (sft m z μ) ν
  | 0, 0 => congrArg (fun t => (t, z.2.1, z.2.2.1, z.2.2.2)) (show z.1 + n + m = z.1 + m + n by lib_nat)
  | 0, 1 => rfl
  | 0, 2 => rfl
  | 0, _ + 3 => rfl
  | 1, 0 => rfl
  | 1, 1 => congrArg (fun t => (z.1, t, z.2.2.1, z.2.2.2)) (show z.2.1 + n + m = z.2.1 + m + n by lib_nat)
  | 1, 2 => rfl
  | 1, _ + 3 => rfl
  | 2, 0 => rfl
  | 2, 1 => rfl
  | 2, 2 => congrArg (fun t => (z.1, z.2.1, t, z.2.2.2)) (show z.2.2.1 + n + m = z.2.2.1 + m + n by lib_nat)
  | 2, _ + 3 => rfl
  | _ + 3, 0 => rfl
  | _ + 3, 1 => rfl
  | _ + 3, 2 => rfl
  | _ + 3, _ + 3 => congrArg (fun t => (z.1, z.2.1, z.2.2.1, t)) (show z.2.2.2 + n + m = z.2.2.2 + m + n by lib_nat)

theorem it_sft (z : Pt) (ν : Nat) : ∀ m, it (fun z μ => sft 1 z μ) ν z m = sft m z ν
  | 0 => match ν with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | _ + 3 => rfl
  | m + 1 => by
    show sft 1 (it (fun z μ => sft 1 z μ) ν z m) ν = _
    rw [it_sft z ν m]
    match ν with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | _ + 3 => rfl

/-- the sum of the three last coordinates -/
def ht (z : Pt) : Nat := z.2.2.2 + (z.2.2.1 + z.2.1)

theorem ht_sft (m : Nat) (z : Pt) : ∀ μ, ht (sft m z μ) ≤ ht z + m
  | 0 => Nat.le_add_right _ _
  | 1 => Nat.le_of_eq (show z.2.2.2 + (z.2.2.1 + (z.2.1 + m)) = z.2.2.2 + (z.2.2.1 + z.2.1) + m by lib_nat)
  | 2 => Nat.le_of_eq (show z.2.2.2 + (z.2.2.1 + m + z.2.1) = z.2.2.2 + (z.2.2.1 + z.2.1) + m by lib_nat)
  | _ + 3 => Nat.le_of_eq (show z.2.2.2 + m + (z.2.2.1 + z.2.1) = z.2.2.2 + (z.2.2.1 + z.2.1) + m by lib_nat)

/-- **every plaquette used by the comb gauge has defect at most s** -/
structure Sm : Prop where
  e32 : ∀ i j k l, O.le (d32 K U i j k l) s
  e31 : ∀ i j k l, O.le (d31 K U i j k l) s
  e30 : ∀ i j k l, O.le (d30 K U i j k l) s
  e21 : ∀ i j k, O.le (d21 K U i j k) s
  e20 : ∀ i j k, O.le (d20 K U i j k) s
  e10 : ∀ i j, O.le (d10 K U i j) s

variable (hU : ∀ i j k l μ, qn K (U i j k l μ) = K.one)
include hU

/-- **the links in the comb gauge** -/
theorem vlk (hs : Sm K O s U) (z : Pt) : ∀ μ, Fu K O (V K (Pc K U) (Uc U) (fun z μ => sft 1 z μ) z μ) (ht z) s
  | 0 => growU K O s (p3 K U z.1 z.2.1 z.2.2.1) (p3 K U (z.1 + 1) z.2.1 z.2.2.1) (fun l => U z.1 z.2.1 z.2.2.1 l 3) (fun l => U z.1 z.2.1 z.2.2.1 l 0) (fun l => U (z.1 + 1) z.2.1 z.2.2.1 l 3)
      (fun _ => rfl) (fun _ => rfl) (u3 K U hU _ _ _) (fun _ => hU _ _ _ _ _) (fun _ => hU _ _ _ _ _) (fun _ => hU _ _ _ _ _) (hs.e30 _ _ _) (z.2.2.1 + (z.2.1 + 0))
      (growU K O s (p2 K U z.1 z.2.1) (p2 K U (z.1 + 1) z.2.1) (fun k => U z.1 z.2.1 k 0 2) (fun k => U z.1 z.2.1 k 0 0) (fun k => U (z.1 + 1) z.2.1 k 0 2)
        (fun _ => rfl) (fun _ => rfl) (u2 K U hU _ _) (fun _ => hU _ _ _ _ _) (fun _ => hU _ _ _ _ _) (fun _ => hU _ _ _ _ _) (hs.e20 _ _) (z.2.1 + 0)
        (growU K O s (p1 K U z.1) (p1 K U (z.1 + 1)) (fun j => U z.1 j 0 0 1) (fun j => U z.1 j 0 0 0) (fun j => U (z.1 + 1) j 0 0 1)
          (fun _ => rfl) (fun _ => rfl) (u1 K U hU _) (fun _ => hU _ _ _ _ _) (fun _ => hU _ _ _ _ _) (fun _ => hU _ _ _ _ _) (hs.e10 _) 0 (nilU K O s _ _ (u0 K U hU (z.1 + 1))) z.2.1) z.2.2.1) z.2.2.2
  | 1 => fu_mono K O s _ _ _ (growU K O s (p3 K U z.1 z.2.1 z.2.2.1) (p3 K U z.1 (z.2.1 + 1) z.2.2.1) (fun l => U z.1 z.2.1 z.2.2.1 l 3) (fun l => U z.1 z.2.1 z.2.2.1 l 1) (fun l => U z.1 (z.2.1 + 1) z.2.2.1 l 3)
      (fun _ => rfl) (fun _ => rfl) (u3 K U hU _ _ _) (fun _ => hU _ _ _ _ _) (fun _ => hU _ _ _ _ _) (fun _ => hU _ _ _ _ _) (hs.e31 _ _ _) (z.2.2.1 + 0)
      (growU K O s (p2 K U z.1 z.2.1) (p2 K U z.1 (z.2.1 + 1)) (fun k => U z.1 z.2.1 k 0 2) (fun k => U z.1 z.2.1 k 0 1) (fun k => U z.1 (z.2.1 + 1) k 0 2)
        (fun _ => rfl) (fun _ => rfl) (u2 K U hU _ _) (fun _ => hU _ _ _ _ _) (fun _ => hU _ _ _ _ _) (fun _ => hU _ _ _ _ _) (hs.e21 _ _) 0 (nilU K O s _ _ (u1 K U hU z.1 (z.2.1 + 1))) z.2.2.1) z.2.2.2)
      (Nat.add_le_add_left (Nat.add_le_add_left (Nat.zero_le _) _) _)
  | 2 => fu_mono K O s _ _ _ (growU K O s (p3 K U z.1 z.2.1 z.2.2.1) (p3 K U z.1 z.2.1 (z.2.2.1 + 1)) (fun l => U z.1 z.2.1 z.2.2.1 l 3) (fun l => U z.1 z.2.1 z.2.2.1 l 2) (fun l => U z.1 z.2.1 (z.2.2.1 + 1) l 3)
      (fun _ => rfl) (fun _ => rfl) (u3 K U hU _ _ _) (fun _ => hU _ _ _ _ _) (fun _ => hU _ _ _ _ _) (fun _ => hU _ _ _ _ _) (hs.e32 _ _ _) 0 (nilU K O s _ _ (u2 K U hU z.1 z.2.1 (z.2.2.1 + 1))) z.2.2.2)
      (Nat.add_le_add_left (Nat.zero_le _) _)
  | _ + 3 => fu_mono K O s _ _ _ (nilU K O s _ _ (u3 K U hU z.1 z.2.1 z.2.2.1 (z.2.2.2 + 1))) (Nat.zero_le _)

/-- **the holonomies of a configuration with small plaquettes on the torus nearly commute** -/
theorem torus_com (h1 : O.le K.zero K.one) (s0 : O.le K.zero s) (hs : Sm K O s U) (L : Nat) (per : ∀ z ρ μ, Uc U (sft L z ρ) μ = Uc U z μ) (μ ν : Nat) :
    O.le (df K (qm K (qm K (hol K (Pc K U) (fun ρ z => sft L z ρ) μ (0, 0, 0, 0)) (hol K (Pc K U) (fun ρ z => sft L z ρ) ν (0, 0, 0, 0)))
      (qc K (qm K (hol K (Pc K U) (fun ρ z => sft L z ρ) ν (0, 0, 0, 0)) (hol K (Pc K U) (fun ρ z => sft L z ρ) μ (0, 0, 0, 0))))))
      (K.mul (cN K (8 * (L * L) * (8 * (L * L)))) s) := by
  have b : ∀ ρ τ i, i < L → Fu K O (V K (Pc K U) (Uc U) (fun z μ => sft 1 z μ) (it (fun z μ => sft 1 z μ) ρ (0, 0, 0, 0) i) ρ) (L + L) s ∧
      Fu K O (V K (Pc K U) (Uc U) (fun z μ => sft 1 z μ) (sft L (it (fun z μ => sft 1 z μ) ρ (0, 0, 0, 0) i) τ) ρ) (L + L) s := fun ρ τ i hi => by
    rw [it_sft]
    have a1 : ht (sft i (0, 0, 0, 0) ρ) ≤ L := Nat.le_trans (ht_sft i (0, 0, 0, 0) ρ) (Nat.le_trans (Nat.le_of_eq (Nat.zero_add i)) (Nat.le_of_lt hi))
    exact ⟨fu_mono K O s _ _ _ (vlk K O s U hU hs _ ρ) (Nat.le_trans a1 (Nat.le_add_right _ _)),
      fu_mono K O s _ _ _ (vlk K O s U hU hs _ ρ) (Nat.le_trans (ht_sft L _ τ) (Nat.add_le_add_right a1 L))⟩
  have c := hol_com K O s (Pc K U) (Uc U) (fun z μ => sft 1 z μ) (fun ρ z => sft L z ρ) (fun z => u3 K U hU _ _ _ _) (fun z μ => hU _ _ _ _ _) L μ ν (0, 0, 0, 0)
    (fun ρ z => (it_sft z ρ L).symm) (sft_com L L _ μ ν) (fun z => per z μ ν) (fun z => per z ν μ) (fun z => sft_com L 1 z μ ν) (fun z => sft_com L 1 z ν μ) (L + L) (b ν μ) (b μ ν)
  rw [show L * (L + L + (L + L)) + L * (L + L + (L + L)) = 8 * (L * L) by lib_nat] at c
  exact fu_df K O s h1 s0 _ _ c

end

end TorusComb

#print axioms TorusComb.fu_df
#print axioms TorusComb.growU
#print axioms TorusComb.hol_step
#print axioms TorusComb.hol_com
#print axioms TorusComb.vlk
#print axioms TorusComb.torus_com
