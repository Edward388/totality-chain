/-
  KineticChain.lean
  From particles to a kinetic equation, in the FluidChain model (T18).

  Lean 4 core plus FTAChain and FluidChain. Proofs are hand-written terms,
  rewriting and case splits closed by `rfl`; no omega / simp / ring / decide /
  norm_num / linarith.

  Counting. An ensemble is a list of worlds; for a fixed cell, a world is the
  list of velocities in that cell after streaming. The one-particle
  distribution is the count `F v E = Σ_worlds #(v in the cell)`, and the
  pair distribution is the count `F2 P E = #(worlds whose cell holds exactly
  the pair P)`. Dividing by the number of worlds gives f and f2.

  Proved here:
    c3Eq_sound, vEq_sound, lEq_sound, *_refl   Bool equality means equality
    fiber                      Σ_{P ∈ Ps} [k = P] g P = g k (k in Ps, no repeats)
    cnt_ins, cnt_sort          sorting keeps counts
    cc_nil, cc_single          empty and one-particle cells do not change
    pair_world                 a two-particle cell, through the pair list
    hierarchy                  exact: F' + Loss2 + L3 = F + Gain2 + G3
                               (the change of f is the pair term in F2 plus
                               the term of cells with ≥ 3 particles)
    hierarchy_dilute           if no cell holds ≥ 3 particles: F' + Loss2 = F + Gain2
    chaos_product              product ensembles: Σ_a Σ_b a b = (Σ a)(Σ b), so f2 = f f
    chaos_not_kept             one collision step destroys the product form (example)
    same_velocity_no_coll      a pair with equal velocities never collides
    pairs_perm, sum_perm       the pair collision is a permutation of the 45 pairs
    balance                    semi-detailed balance: class-constant weights make
                               the closed gain equal to the closed loss
    moment_cell, moments_exact, moments_closed
                               N, Mx, My, E moments of both collision terms vanish
-/
import FluidChain

namespace KineticChain
open FTAChain FluidChain

/-! ## Sums and gates -/

def sumL {A : Type} (f : A → Nat) : List A → Nat
  | [] => 0
  | a :: as => f a + sumL f as

def gate : Bool → Nat → Nat
  | true, x => x
  | false, _ => 0

theorem sumL_ext {A : Type} (f g : A → Nat) (h : ∀ a, f a = g a) : ∀ l, sumL f l = sumL g l
  | [] => rfl
  | a :: as => by
    show f a + sumL f as = g a + sumL g as
    rw [h a, sumL_ext f g h as]

theorem sumL_add {A : Type} (f g : A → Nat) : ∀ l, sumL (fun a => f a + g a) l = sumL f l + sumL g l
  | [] => rfl
  | a :: as => by
    show f a + g a + sumL (fun a => f a + g a) as = f a + sumL f as + (g a + sumL g as)
    rw [sumL_add f g as]
    exact mid4 _ _ _ _

theorem sumL_mul {A : Type} (f : A → Nat) (c : Nat) : ∀ l, sumL (fun a => f a * c) l = sumL f l * c
  | [] => (nzero_mul c).symm
  | a :: as => by
    show f a * c + sumL (fun a => f a * c) as = (f a + sumL f as) * c
    rw [sumL_mul f c as, nright_distrib]

theorem sumL_cmul {A : Type} (f : A → Nat) (c : Nat) : ∀ l, sumL (fun a => c * f a) l = c * sumL f l
  | [] => rfl
  | a :: as => by
    show c * f a + sumL (fun a => c * f a) as = c * (f a + sumL f as)
    rw [sumL_cmul f c as, nleft_distrib]

theorem sumL_swap {A B : Type} (g : A → B → Nat) (bs : List B) :
    ∀ as : List A, sumL (fun a => sumL (fun b => g a b) bs) as = sumL (fun b => sumL (fun a => g a b) as) bs
  | [] => by
    show 0 = sumL (fun b => 0) bs
    exact (zeros bs).symm
  | a :: as => by
    show sumL (fun b => g a b) bs + sumL (fun a => sumL (fun b => g a b) bs) as
      = sumL (fun b => g a b + sumL (fun a => g a b) as) bs
    rw [sumL_swap g bs as, sumL_add]
where
  zeros : ∀ l : List B, sumL (fun _ => 0) l = 0
    | [] => rfl
    | _ :: l => by
      show 0 + sumL (fun _ => 0) l = 0
      rw [zeros l]

theorem gate_mul (b : Bool) (x : Nat) : gate b x = gate b 1 * x := by
  cases b with
  | true => exact (Nat.one_mul x).symm
  | false => exact (nzero_mul x).symm

theorem gate_and_false (b : Bool) (x : Nat) : gate (false && b) x = 0 := rfl

/-! ## Bool equality is equality -/

theorem c3Eq_sound : ∀ a b : C3, c3Eq a b = true → a = b := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact Bool.noConfusion h

theorem c3Eq_refl : ∀ a : C3, c3Eq a a = true := by
  intro a
  cases a <;> rfl

theorem vEq_sound (u v : V) (h : vEq u v = true) : u = v := by
  have h1 := c3Eq_sound u.1 v.1 (and_true_l h)
  have h2 := c3Eq_sound u.2 v.2 (and_true_r h)
  cases u with
  | mk a b => cases v with
    | mk c d =>
      show (a, b) = (c, d)
      have e1 : a = c := h1
      have e2 : b = d := h2
      rw [e1, e2]

theorem vEq_refl (u : V) : vEq u u = true := by
  show (c3Eq u.1 u.1 && c3Eq u.2 u.2) = true
  rw [c3Eq_refl, c3Eq_refl]
  rfl

theorem lEq_sound : ∀ k P : List V, lEq k P = true → k = P
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | u :: us, v :: vs, h => by
    rw [vEq_sound u v (and_true_l h), lEq_sound us vs (and_true_r h)]

theorem lEq_refl : ∀ k : List V, lEq k k = true
  | [] => rfl
  | u :: us => by
    show (vEq u u && lEq us us) = true
    rw [vEq_refl, lEq_refl us]
    rfl

def llEq : List (List V) → List (List V) → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | P :: Ps, Q :: Qs => lEq P Q && llEq Ps Qs

theorem llEq_sound : ∀ A B : List (List V), llEq A B = true → A = B
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | P :: Ps, Q :: Qs, h => by
    rw [lEq_sound P Q (and_true_l h), llEq_sound Ps Qs (and_true_r h)]

/-! ## Membership and the fiber lemma -/

def memB (k : List V) : List (List V) → Bool
  | [] => false
  | P :: Ps => lEq k P || memB k Ps

def nodupB : List (List V) → Bool
  | [] => true
  | P :: Ps => !(memB P Ps) && nodupB Ps

theorem or_false_l {a b : Bool} (h : (a || b) = true) (ha : a = false) : b = true := by
  rw [ha] at h
  exact h

theorem fiber_zero (k : List V) (g : List V → Nat) :
    ∀ Ps, memB k Ps = false → sumL (fun P => gate (lEq k P) (g P)) Ps = 0
  | [], _ => rfl
  | P :: Ps, h => by
    show gate (lEq k P) (g P) + sumL (fun P => gate (lEq k P) (g P)) Ps = 0
    cases e : lEq k P with
    | true =>
      have h' : (lEq k P || memB k Ps) = false := h
      rw [e] at h'
      exact Bool.noConfusion h'
    | false =>
      have h' : (lEq k P || memB k Ps) = false := h
      rw [e] at h'
      show 0 + _ = 0
      rw [fiber_zero k g Ps h']

/-- **Fiber lemma.** If `k` is in the list and the list has no repeats, the
    indicator sum picks out `g k`. -/
theorem fiber (k : List V) (g : List V → Nat) :
    ∀ Ps, memB k Ps = true → nodupB Ps = true → sumL (fun P => gate (lEq k P) (g P)) Ps = g k
  | [], h, _ => Bool.noConfusion h
  | P :: Ps, h, hn => by
    show gate (lEq k P) (g P) + sumL (fun P => gate (lEq k P) (g P)) Ps = g k
    have hn1 : memB P Ps = false := by
      cases e : memB P Ps with
      | false => rfl
      | true =>
        have hn' : (!(memB P Ps) && nodupB Ps) = true := hn
        rw [e] at hn'
        exact Bool.noConfusion hn'
    have hn2 : nodupB Ps = true := and_true_r hn
    cases e : lEq k P with
    | true =>
      have kP : k = P := lEq_sound k P e
      show g P + _ = g k
      rw [← kP] at hn1
      rw [fiber_zero k g Ps hn1, ← kP]
      rfl
    | false =>
      show 0 + _ = g k
      rw [nzero_add]
      exact fiber k g Ps (or_false_l h e) hn2

/-! ## Counting velocities, sorting -/

/-- Number of copies of `v` in a cell. -/
def cntV (v : V) : List V → Nat
  | [] => 0
  | u :: us => ind (vEq u v) + cntV v us

def insV (u : V) : List V → List V
  | [] => [u]
  | w :: ws => sel (sb (idx u) (idx w)) (u :: w :: ws) (w :: insV u ws)

def sortV : List V → List V
  | [] => []
  | u :: us => insV u (sortV us)

theorem cnt_ins (v u : V) : ∀ l, cntV v (insV u l) = ind (vEq u v) + cntV v l
  | [] => rfl
  | w :: ws => by
    show cntV v (sel (sb (idx u) (idx w)) (u :: w :: ws) (w :: insV u ws)) = _
    cases sb (idx u) (idx w) with
    | zero => rfl
    | succ k =>
      show ind (vEq w v) + cntV v (insV u ws) = ind (vEq u v) + (ind (vEq w v) + cntV v ws)
      rw [cnt_ins v u ws]
      exact nadd_left_comm _ _ _

theorem cnt_sort (v : V) : ∀ l, cntV v (sortV l) = cntV v l
  | [] => rfl
  | u :: us => by
    show cntV v (insV u (sortV us)) = ind (vEq u v) + cntV v us
    rw [cnt_ins, cnt_sort v us]

/-- The cell collision on any list of velocities: sort, then `cellColl`. -/
def cc (M : List V) : List V := cellColl (sortV M)

/-- The 45 sorted pairs. -/
def pairs2 : List (List V) := msets allV 2

theorem pairs2_nodup : nodupB pairs2 = true := rfl

theorem pairs2_mem (a b : V) : memB (sortV [a, b]) pairs2 = true := by
  cases a with
  | mk a1 a2 => cases b with
    | mk b1 b2 => cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl

theorem cc_nil : cc [] = [] := rfl

theorem cc_single (a : V) : cc [a] = [a] := by
  cases a with
  | mk a1 a2 => cases a1 <;> cases a2 <;> rfl

/-- **A pair of equal velocities never collides** (its class has one element). -/
theorem same_velocity_no_coll (a : V) : cc [a, a] = [a, a] := by
  cases a with
  | mk a1 a2 => cases a1 <;> cases a2 <;> rfl

/-! ## The exact hierarchy -/

/-- At most two particles. -/
def small : List V → Bool
  | [] => true
  | [_] => true
  | [_, _] => true
  | _ :: _ :: _ :: _ => false

/-- One-particle count after the step. -/
def Fnext (v : V) (E : List (List V)) : Nat := sumL (fun M => cntV v (cc M)) E

/-- One-particle count after streaming, before the collision. -/
def Fstr (v : V) (E : List (List V)) : Nat := sumL (fun M => cntV v M) E

/-- Pair count: worlds whose cell holds exactly the pair `P` (and nothing else). -/
def F2 (P : List V) (E : List (List V)) : Nat := sumL (fun M => gate (small M && lEq (sortV M) P) 1) E

/-- Gain and loss of `v` from two-particle cells, written with `F2`. -/
def Gain2 (v : V) (E : List (List V)) : Nat := sumL (fun P => F2 P E * cntV v (cellColl P)) pairs2
def Loss2 (v : V) (E : List (List V)) : Nat := sumL (fun P => F2 P E * cntV v P) pairs2

/-- The same from cells with three or more particles. -/
def G3 (v : V) (E : List (List V)) : Nat := sumL (fun M => gate (!(small M)) (cntV v (cc M))) E
def L3 (v : V) (E : List (List V)) : Nat := sumL (fun M => gate (!(small M)) (cntV v M)) E

/-- Per world: the two-particle indicator sum, through the pair list. -/
theorem pair_world (M : List V) (g : List V → Nat) :
    sumL (fun P => gate (small M && lEq (sortV M) P) (g P)) pairs2
      = gate (small M && memB (sortV M) pairs2) (g (sortV M)) := by
  cases hs : small M with
  | false => exact fiber_zero_all _
  | true =>
    show sumL (fun P => gate (lEq (sortV M) P) (g P)) pairs2 = gate (memB (sortV M) pairs2) (g (sortV M))
    cases hm : memB (sortV M) pairs2 with
    | true => exact fiber (sortV M) g pairs2 hm pairs2_nodup
    | false => exact fiber_zero (sortV M) g pairs2 hm
where
  fiber_zero_all : ∀ Ps : List (List V), sumL (fun P => gate (false && lEq (sortV M) P) (g P)) Ps = 0
    | [] => rfl
    | _ :: Ps => by
      show 0 + _ = 0
      rw [fiber_zero_all Ps]

theorem gate_true (x : Nat) : gate true x = x := rfl
theorem gate_false (x : Nat) : gate false x = 0 := rfl

theorem single_not_pair (a : V) : memB (sortV [a]) pairs2 = false := by
  cases a with
  | mk a1 a2 => cases a1 <;> cases a2 <;> rfl

/-- One world, all four shapes of cell. -/
theorem world_identity (v : V) (M : List V) :
    cntV v (cc M) + gate (small M && memB (sortV M) pairs2) (cntV v (sortV M))
        + gate (!(small M)) (cntV v M)
      = cntV v M + gate (small M && memB (sortV M) pairs2) (cntV v (cellColl (sortV M)))
        + gate (!(small M)) (cntV v (cc M)) := by
  match M with
  | [] => rfl
  | [a] =>
    have h1 : (small [a] && memB (sortV [a]) pairs2) = false := by
      rw [single_not_pair]
      rfl
    have h2 : (!(small [a])) = false := rfl
    rw [h1, h2, gate_false, gate_false, gate_false, gate_false, cc_single]
  | [a, b] =>
    have h1 : (small [a, b] && memB (sortV [a, b]) pairs2) = true := by
      rw [pairs2_mem]
      rfl
    have h2 : (!(small [a, b])) = false := rfl
    rw [h1, h2, gate_true, gate_true, gate_false, gate_false, Nat.add_zero, Nat.add_zero, cnt_sort]
    exact nadd_comm _ _
  | a :: b :: c :: rest =>
    have h1 : (small (a :: b :: c :: rest) && memB (sortV (a :: b :: c :: rest)) pairs2) = false := rfl
    have h2 : (!(small (a :: b :: c :: rest))) = true := rfl
    rw [h1, h2, gate_true, gate_true, gate_false, gate_false, Nat.add_zero, Nat.add_zero]
    exact nadd_comm _ _

theorem gain2_eq (v : V) (E : List (List V)) :
    Gain2 v E = sumL (fun M => gate (small M && memB (sortV M) pairs2) (cntV v (cellColl (sortV M)))) E := by
  show sumL (fun P => sumL (fun M => gate (small M && lEq (sortV M) P) 1) E * cntV v (cellColl P)) pairs2 = _
  have e1 : sumL (fun P => sumL (fun M => gate (small M && lEq (sortV M) P) 1) E * cntV v (cellColl P)) pairs2
      = sumL (fun P => sumL (fun M => gate (small M && lEq (sortV M) P) (cntV v (cellColl P))) E) pairs2 :=
    sumL_ext _ _ (fun P => by
      rw [← sumL_mul]
      exact sumL_ext _ _ (fun M => (gate_mul _ _).symm) E) pairs2
  rw [e1, ← sumL_swap]
  exact sumL_ext _ _ (fun M => pair_world M (fun P => cntV v (cellColl P))) E

theorem loss2_eq (v : V) (E : List (List V)) :
    Loss2 v E = sumL (fun M => gate (small M && memB (sortV M) pairs2) (cntV v (sortV M))) E := by
  show sumL (fun P => sumL (fun M => gate (small M && lEq (sortV M) P) 1) E * cntV v P) pairs2 = _
  have e1 : sumL (fun P => sumL (fun M => gate (small M && lEq (sortV M) P) 1) E * cntV v P) pairs2
      = sumL (fun P => sumL (fun M => gate (small M && lEq (sortV M) P) (cntV v P)) E) pairs2 :=
    sumL_ext _ _ (fun P => by
      rw [← sumL_mul]
      exact sumL_ext _ _ (fun M => (gate_mul _ _).symm) E) pairs2
  rw [e1, ← sumL_swap]
  exact sumL_ext _ _ (fun M => pair_world M (fun P => cntV v P)) E

/-- **The exact hierarchy.** For every ensemble and every velocity:
    `F'(v) + Loss2(v) + L3(v) = F(v) + Gain2(v) + G3(v)`.
    The change of the one-particle count is the two-particle collision term,
    written with the pair count `F2`, plus the term of cells with ≥ 3 particles. -/
theorem hierarchy (v : V) (E : List (List V)) :
    Fnext v E + Loss2 v E + L3 v E = Fstr v E + Gain2 v E + G3 v E := by
  rw [gain2_eq, loss2_eq]
  show sumL _ E + sumL _ E + sumL _ E = sumL _ E + sumL _ E + sumL _ E
  rw [← sumL_add, ← sumL_add, ← sumL_add, ← sumL_add]
  exact sumL_ext _ _ (world_identity v) E

/-- Every world has at most two particles in the cell. -/
def AllSmall : List (List V) → Prop
  | [] => True
  | M :: Ms => small M = true ∧ AllSmall Ms

theorem g3_zero (v : V) : ∀ E, AllSmall E → G3 v E = 0
  | [], _ => rfl
  | M :: Ms, h => by
    show gate (!(small M)) (cntV v (cc M)) + G3 v Ms = 0
    rw [h.1, g3_zero v Ms h.2]
    rfl

theorem l3_zero (v : V) : ∀ E, AllSmall E → L3 v E = 0
  | [], _ => rfl
  | M :: Ms, h => by
    show gate (!(small M)) (cntV v M) + L3 v Ms = 0
    rw [h.1, l3_zero v Ms h.2]
    rfl

/-- **Dilute case.** If no cell holds three or more particles, the change of
    `F` is exactly the pair collision term in `F2`:
    `F'(v) + Loss2(v) = F(v) + Gain2(v)`. -/
theorem hierarchy_dilute (v : V) (E : List (List V)) (h : AllSmall E) :
    Fnext v E + Loss2 v E = Fstr v E + Gain2 v E := by
  have e := hierarchy v E
  rw [g3_zero v E h, l3_zero v E h, Nat.add_zero, Nat.add_zero] at e
  exact e

/-! ## Molecular chaos: when it holds, and that one step breaks it -/

/-- **Product ensembles factorise.** If the occupations of two velocities are
    chosen independently (all pairs `(a, b)` from `A × B`), then
    `Σ_a Σ_b a b = (Σ a)(Σ b)`: the pair density is the product of the
    one-particle densities, `f2 = f f`. -/
theorem chaos_product (A B : List Nat) :
    sumL (fun a => sumL (fun b => a * b) B) A = sumL (fun a => a) A * sumL (fun b => b) B := by
  have e : sumL (fun a => sumL (fun b => a * b) B) A = sumL (fun a => a * sumL (fun b => b) B) A :=
    sumL_ext _ _ (fun a => sumL_cmul (fun b => b) a B) A
  rw [e, sumL_mul]

/-- Two velocities `(1,0)` and `(-1,0)`, each present or absent independently:
    four worlds, a product ensemble. -/
def chaosEns : List (List V) := [[], [(.p, .z)], [(.m, .z)], [(.m, .z), (.p, .z)]]

/-- **Chaos is not kept by a step.** Before the collision,
    `4 · Σ n₊ n₋ = (Σ n₊)(Σ n₋)`: with four worlds, `f2 = 1/4 = (1/2)(1/2) = f f`.
    After one collision the turned velocities `(0,1)` and `(0,-1)` have
    `4 · Σ n_↑ n_↓ = 4` but `(Σ n_↑)(Σ n_↓) = 1`: `f2 = 1/4 ≠ 1/16 = f f`. -/
theorem chaos_not_kept :
    4 * sumL (fun M => cntV (.p, .z) M * cntV (.m, .z) M) chaosEns
        = sumL (fun M => cntV (.p, .z) M) chaosEns * sumL (fun M => cntV (.m, .z) M) chaosEns ∧
    4 * sumL (fun M => cntV (.z, .p) (cc M) * cntV (.z, .m) (cc M)) chaosEns = 4 ∧
    sumL (fun M => cntV (.z, .p) (cc M)) chaosEns * sumL (fun M => cntV (.z, .m) (cc M)) chaosEns = 1 :=
  ⟨rfl, rfl, rfl⟩

/-! ## Semi-detailed balance -/

/-- A commutative monoid, given by its operations and laws. -/
structure ACM (R : Type) where
  add : R → R → R
  zero : R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a

section Monoid
variable {R : Type} (K : ACM R)

def sumR {A : Type} (f : A → R) : List A → R
  | [] => K.zero
  | a :: as => K.add (f a) (sumR f as)

/-- `n • x`. -/
def nsm (x : R) : Nat → R
  | 0 => K.zero
  | n + 1 => K.add x (nsm x n)

def keyP (P : List V) : Nat := sumL (fun u => idx u) P + 9 * idx (headOr (.z, .z) P)

def insL (P : List V) : List (List V) → List (List V)
  | [] => [P]
  | Q :: Qs => sel (sb (keyP P) (keyP Q)) (P :: Q :: Qs) (Q :: insL P Qs)

def sortL : List (List V) → List (List V)
  | [] => []
  | P :: Ps => insL P (sortL Ps)

theorem sumR_ins (f : List V → R) (P : List V) :
    ∀ l, sumR K f (insL P l) = K.add (f P) (sumR K f l)
  | [] => rfl
  | Q :: Qs => by
    show sumR K f (sel (sb (keyP P) (keyP Q)) (P :: Q :: Qs) (Q :: insL P Qs)) = _
    cases sb (keyP P) (keyP Q) with
    | zero => rfl
    | succ k =>
      show K.add (f Q) (sumR K f (insL P Qs)) = K.add (f P) (K.add (f Q) (sumR K f Qs))
      rw [sumR_ins f P Qs, ← K.add_assoc, K.add_comm (f Q) (f P), K.add_assoc]

theorem sumR_sort (f : List V → R) : ∀ l, sumR K f (sortL l) = sumR K f l
  | [] => rfl
  | P :: Ps => by
    show sumR K f (insL P (sortL Ps)) = K.add (f P) (sumR K f Ps)
    rw [sumR_ins, sumR_sort f Ps]

theorem sumR_map (f : List V → R) (g : List V → List V) :
    ∀ l, sumR K f (l.map g) = sumR K (fun P => f (g P)) l
  | [] => rfl
  | P :: Ps => by
    show K.add (f (g P)) (sumR K f (Ps.map g)) = K.add (f (g P)) (sumR K (fun P => f (g P)) Ps)
    rw [sumR_map f g Ps]

theorem sumR_ext {A : Type} (f g : A → R) (h : ∀ a, f a = g a) : ∀ l, sumR K f l = sumR K g l
  | [] => rfl
  | a :: as => by
    show K.add (f a) (sumR K f as) = K.add (g a) (sumR K g as)
    rw [h a, sumR_ext f g h as]

/-- The 45 pairs, written out. -/
def pairsLit : List (List V) :=
    [[(.p, .p), (.p, .p)], [(.p, .z), (.p, .p)], [(.p, .z), (.p, .z)], [(.p, .m), (.p, .p)], [(.p,
    .m), (.p, .z)], [(.p, .m), (.p, .m)], [(.z, .p), (.p, .p)], [(.z, .p), (.p, .z)], [(.z, .p),
    (.p, .m)], [(.z, .p), (.z, .p)], [(.z, .z), (.p, .p)], [(.z, .z), (.p, .z)], [(.z, .z), (.p,
    .m)], [(.z, .z), (.z, .p)], [(.z, .z), (.z, .z)], [(.z, .m), (.p, .p)], [(.z, .m), (.p, .z)],
    [(.z, .m), (.p, .m)], [(.z, .m), (.z, .p)], [(.z, .m), (.z, .z)], [(.z, .m), (.z, .m)], [(.m,
    .p), (.p, .p)], [(.m, .p), (.p, .z)], [(.m, .p), (.p, .m)], [(.m, .p), (.z, .p)], [(.m, .p),
    (.z, .z)], [(.m, .p), (.z, .m)], [(.m, .p), (.m, .p)], [(.m, .z), (.p, .p)], [(.m, .z), (.p,
    .z)], [(.m, .z), (.p, .m)], [(.m, .z), (.z, .p)], [(.m, .z), (.z, .z)], [(.m, .z), (.z, .m)],
    [(.m, .z), (.m, .p)], [(.m, .z), (.m, .z)], [(.m, .m), (.p, .p)], [(.m, .m), (.p, .z)], [(.m,
    .m), (.p, .m)], [(.m, .m), (.z, .p)], [(.m, .m), (.z, .z)], [(.m, .m), (.z, .m)], [(.m, .m),
    (.m, .p)], [(.m, .m), (.m, .z)], [(.m, .m), (.m, .m)]]

/-- Their images under the collision, written out. -/
def collLit : List (List V) :=
    [[(.p, .p), (.p, .p)], [(.p, .z), (.p, .p)], [(.p, .z), (.p, .z)], [(.p, .m), (.p, .p)], [(.p,
    .m), (.p, .z)], [(.p, .m), (.p, .m)], [(.z, .p), (.p, .p)], [(.z, .z), (.p, .p)], [(.z, .m),
    (.p, .p)], [(.z, .p), (.z, .p)], [(.z, .p), (.p, .z)], [(.z, .z), (.p, .z)], [(.z, .m), (.p,
    .z)], [(.z, .z), (.z, .p)], [(.z, .z), (.z, .z)], [(.z, .p), (.p, .m)], [(.z, .z), (.p, .m)],
    [(.z, .m), (.p, .m)], [(.m, .z), (.p, .z)], [(.z, .m), (.z, .z)], [(.z, .m), (.z, .m)], [(.m,
    .p), (.p, .p)], [(.m, .z), (.p, .p)], [(.m, .m), (.p, .p)], [(.m, .p), (.z, .p)], [(.m, .z),
    (.z, .p)], [(.m, .m), (.z, .p)], [(.m, .p), (.m, .p)], [(.m, .p), (.p, .z)], [(.z, .m), (.z,
    .p)], [(.m, .m), (.p, .z)], [(.m, .p), (.z, .z)], [(.m, .z), (.z, .z)], [(.m, .m), (.z, .z)],
    [(.m, .z), (.m, .p)], [(.m, .z), (.m, .z)], [(.m, .p), (.p, .m)], [(.m, .z), (.p, .m)], [(.m,
    .m), (.p, .m)], [(.m, .p), (.z, .m)], [(.m, .z), (.z, .m)], [(.m, .m), (.z, .m)], [(.m, .m),
    (.m, .p)], [(.m, .m), (.m, .z)], [(.m, .m), (.m, .m)]]

set_option maxRecDepth 100000 in
theorem pairs2_lit : pairs2 = pairsLit := llEq_sound _ _ (by rfl)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem map_lit : pairs2.map cellColl = collLit := llEq_sound _ _ (by rfl)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- **The pair collision permutes the 45 pairs**: sorting the images gives the
    sorted pairs. -/
theorem pairs_perm : sortL collLit = sortL pairsLit := llEq_sound _ _ (by rfl)

/-- Summing over the collided pairs is summing over the pairs. -/
theorem sum_perm (f : List V → R) :
    sumR K (fun P => f (cellColl P)) pairs2 = sumR K f pairs2 :=
  calc sumR K (fun P => f (cellColl P)) pairs2 = sumR K f (pairs2.map cellColl) := (sumR_map K f cellColl pairs2).symm
    _ = sumR K f collLit := by rw [map_lit]
    _ = sumR K f (sortL collLit) := (sumR_sort K f collLit).symm
    _ = sumR K f (sortL pairsLit) := by rw [pairs_perm]
    _ = sumR K f pairsLit := sumR_sort K f pairsLit
    _ = sumR K f pairs2 := by rw [pairs2_lit]

/-- **Semi-detailed balance.** If the pair weight `F` (for example
    `f_u f_w` with `f` a function of the conserved quantities) is the same on
    a pair and on its collided pair, the closed gain of every velocity equals
    its closed loss. -/
theorem balance (F : List V → R) (hF : ∀ P, F (cellColl P) = F P) (v : V) :
    sumR K (fun P => nsm K (F P) (cntV v (cellColl P))) pairs2
      = sumR K (fun P => nsm K (F P) (cntV v P)) pairs2 := by
  have e : sumR K (fun P => nsm K (F P) (cntV v (cellColl P))) pairs2
      = sumR K (fun P => nsm K (F (cellColl P)) (cntV v (cellColl P))) pairs2 :=
    sumR_ext K _ _ (fun P => by rw [hF P]) pairs2
  rw [e]
  exact sum_perm K (fun P => nsm K (F P) (cntV v P))

end Monoid

/-! ## Moments: the collision terms carry no number, momentum or energy -/

def memV (k : V) : List V → Bool
  | [] => false
  | u :: us => vEq k u || memV k us

def nodupV : List V → Bool
  | [] => true
  | u :: us => !(memV u us) && nodupV us

theorem memV_all (u : V) : memV u allV = true := by
  cases u with
  | mk a b => cases a <;> cases b <;> rfl

theorem fiber_zeroV (k : V) (g : V → Nat) :
    ∀ us, memV k us = false → sumL (fun u => gate (vEq k u) (g u)) us = 0
  | [], _ => rfl
  | u :: us, h => by
    show gate (vEq k u) (g u) + sumL (fun u => gate (vEq k u) (g u)) us = 0
    cases e : vEq k u with
    | true =>
      have h' : (vEq k u || memV k us) = false := h
      rw [e] at h'
      exact Bool.noConfusion h'
    | false =>
      have h' : (vEq k u || memV k us) = false := h
      rw [e] at h'
      show 0 + _ = 0
      rw [fiber_zeroV k g us h']

theorem fiberV2 (k : V) (g : V → Nat) :
    ∀ us, memV k us = true → nodupV us = true → sumL (fun u => gate (vEq k u) (g u)) us = g k
  | [], h, _ => Bool.noConfusion h
  | u :: us, h, hn => by
    show gate (vEq k u) (g u) + sumL (fun u => gate (vEq k u) (g u)) us = g k
    have hn1 : memV u us = false := by
      cases e : memV u us with
      | false => rfl
      | true =>
        have hn' : (!(memV u us) && nodupV us) = true := hn
        rw [e] at hn'
        exact Bool.noConfusion hn'
    have hn2 : nodupV us = true := and_true_r hn
    cases e : vEq k u with
    | true =>
      have ku : k = u := vEq_sound k u e
      show g u + _ = g k
      rw [← ku] at hn1
      rw [fiber_zeroV k g us hn1, ← ku]
      rfl
    | false =>
      show 0 + _ = g k
      rw [nzero_add]
      exact fiberV2 k g us (or_false_l h e) hn2

theorem gate_ind (b : Bool) (x : Nat) : x * ind b = gate b x := by
  cases b with
  | true => exact Nat.mul_one x
  | false => rfl

/-- `Σ_v w(v) [u = v] = w(u)`. -/
theorem pick (w : V → Nat) (u : V) : sumL (fun v => w v * ind (vEq u v)) allV = w u := by
  have e : sumL (fun v => w v * ind (vEq u v)) allV = sumL (fun v => gate (vEq u v) (w v)) allV :=
    sumL_ext _ _ (fun v => gate_ind _ _) allV
  rw [e]
  exact fiberV u w
where
  fiberV (u : V) (w : V → Nat) : sumL (fun v => gate (vEq u v) (w v)) allV = w u :=
    fiberV2 u w allV (memV_all u) rfl

/-- `Σ_v w(v) · #(v in M) = Σ_{u ∈ M} w(u)`. -/
theorem moment_cell (w : V → Nat) : ∀ M, sumL (fun v => w v * cntV v M) allV = vsum w M
  | [] => sumL_zero
  | u :: us => by
    show sumL (fun v => w v * (ind (vEq u v) + cntV v us)) allV = w u + vsum w us
    have e : sumL (fun v => w v * (ind (vEq u v) + cntV v us)) allV
        = sumL (fun v => w v * ind (vEq u v) + w v * cntV v us) allV :=
      sumL_ext _ _ (fun v => nleft_distrib _ _ _) allV
    rw [e, sumL_add, pick, moment_cell w us]
where
  sumL_zero : sumL (fun v => w v * cntV v []) allV = vsum w [] := rfl

/-- **The exact collision term has no moments**: for `w` one of the four
    conserved weights, `Σ_v w(v) F'(v) = Σ_v w(v) F(v)` in every cell. -/
theorem moments_exact (w : V → Nat) (hw : CellCons w) (E : List (List V)) :
    sumL (fun v => w v * Fnext v E) allV = sumL (fun v => w v * Fstr v E) allV := by
  show sumL (fun v => w v * sumL (fun M => cntV v (cc M)) E) allV
    = sumL (fun v => w v * sumL (fun M => cntV v M) E) allV
  have e1 : ∀ (g : V → List V → Nat),
      sumL (fun v => w v * sumL (fun M => g v M) E) allV
        = sumL (fun M => sumL (fun v => w v * g v M) allV) E := fun g =>
    (sumL_ext _ _ (fun v => (sumL_cmul (fun M => g v M) (w v) E).symm) allV).trans
      (sumL_swap (fun v M => w v * g v M) E allV)
  rw [e1 (fun v M => cntV v (cc M)), e1 (fun v M => cntV v M)]
  exact sumL_ext _ _ (fun M => by
    rw [moment_cell, moment_cell]
    exact hw (sortV M) |>.trans (vsum_sort w M)) E
where
  vsum_sort (w : V → Nat) (M : List V) : vsum w (sortV M) = vsum w M := by
    rw [← moment_cell w (sortV M), ← moment_cell w M]
    exact sumL_ext _ _ (fun v => by rw [cnt_sort]) allV

/-- **The closed (two-particle) collision term has no moments either**, for
    any pair weights `F2`: `Σ_v w(v) Gain2(v) = Σ_v w(v) Loss2(v)`. -/
theorem moments_closed (w : V → Nat) (hw : CellCons w) (G : List V → Nat) :
    sumL (fun v => w v * sumL (fun P => G P * cntV v (cellColl P)) pairs2) allV
      = sumL (fun v => w v * sumL (fun P => G P * cntV v P) pairs2) allV := by
  have e1 : ∀ (g : V → List V → Nat),
      sumL (fun v => w v * sumL (fun P => G P * g v P) pairs2) allV
        = sumL (fun P => G P * sumL (fun v => w v * g v P) allV) pairs2 := fun g =>
    ((sumL_ext _ _ (fun v => (sumL_cmul (fun P => G P * g v P) (w v) pairs2).symm) allV).trans
      (sumL_swap (fun v P => w v * (G P * g v P)) pairs2 allV)).trans
      (sumL_ext _ _ (fun P => (sumL_ext _ _ (fun v => by
          rw [← nmul_assoc, nmul_comm (w v) (G P), nmul_assoc]) allV).trans
        (sumL_cmul (fun v => w v * g v P) (G P) allV)) pairs2)
  rw [e1 (fun v P => cntV v (cellColl P)), e1 (fun v P => cntV v P)]
  refine sumL_ext _ _ (fun P => ?_) pairs2
  rw [moment_cell, moment_cell, hw P]

end KineticChain

#print axioms KineticChain.sumL_ext
#print axioms KineticChain.sumL_add
#print axioms KineticChain.sumL_mul
#print axioms KineticChain.sumL_cmul
#print axioms KineticChain.sumL_swap
#print axioms KineticChain.gate_mul
#print axioms KineticChain.gate_and_false
#print axioms KineticChain.c3Eq_sound
#print axioms KineticChain.c3Eq_refl
#print axioms KineticChain.vEq_sound
#print axioms KineticChain.vEq_refl
#print axioms KineticChain.lEq_sound
#print axioms KineticChain.lEq_refl
#print axioms KineticChain.llEq_sound
#print axioms KineticChain.or_false_l
#print axioms KineticChain.fiber_zero
#print axioms KineticChain.fiber
#print axioms KineticChain.cnt_ins
#print axioms KineticChain.cnt_sort
#print axioms KineticChain.pairs2_nodup
#print axioms KineticChain.pairs2_mem
#print axioms KineticChain.cc_nil
#print axioms KineticChain.cc_single
#print axioms KineticChain.same_velocity_no_coll
#print axioms KineticChain.pair_world
#print axioms KineticChain.gate_true
#print axioms KineticChain.gate_false
#print axioms KineticChain.single_not_pair
#print axioms KineticChain.world_identity
#print axioms KineticChain.gain2_eq
#print axioms KineticChain.loss2_eq
#print axioms KineticChain.hierarchy
#print axioms KineticChain.g3_zero
#print axioms KineticChain.l3_zero
#print axioms KineticChain.hierarchy_dilute
#print axioms KineticChain.chaos_product
#print axioms KineticChain.chaos_not_kept
#print axioms KineticChain.sumR_ins
#print axioms KineticChain.sumR_sort
#print axioms KineticChain.sumR_map
#print axioms KineticChain.sumR_ext
#print axioms KineticChain.pairs2_lit
#print axioms KineticChain.map_lit
#print axioms KineticChain.pairs_perm
#print axioms KineticChain.sum_perm
#print axioms KineticChain.balance
#print axioms KineticChain.memV_all
#print axioms KineticChain.fiber_zeroV
#print axioms KineticChain.fiberV2
#print axioms KineticChain.gate_ind
#print axioms KineticChain.pick
#print axioms KineticChain.moment_cell
#print axioms KineticChain.moments_exact
#print axioms KineticChain.moments_closed
