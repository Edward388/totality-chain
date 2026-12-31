/-
  lib/acc/AccGoodMajor.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, S2 (b) good_major of window 5):
  more than half of the seed lists are good for all layers at once. The seeds of a layered circuit are lists of
  per-layer seed tuples (one TupB p n t space per layer); for a fixed input each layer has a 0/1 bad-seed indicator.
  If every layer satisfies 2 · L · #bad_layer < p^(n t) (L layers), then 2 · #(seed lists bad in some layer) is
  less than the number of all seed lists. For a layer whose gate indicators are AllRare, the hypothesis follows from
  2 · L · G < p^t (G gates) by the union bound (union_rounds).
    LB, cntP, totP, orN, badS      product counting over the layers, any-layer bad indicator
    cntT_mul, cntP_mul, cntP_add, cntP_mono, cntP_const, totP_cons, totP_pos
    bad_le, bad_lt                 2 L · #bad ≤ (<) m · #all for m layers
    good_major_gen                 2 · #bad < #all
    layer_rate                     AllRare and 2 L G < p^t give the per-layer rate
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMajShare
import lib.acc.AccRSFail

namespace LibAccGoodMajor
open LibAccRSCount LibAccRSRounds LibAccUnion LibAccGoodSeed LibAccRSFail LibAccMajShare

/-- one layer of seeds: (p, n, t) and its bad-seed indicator. -/
abbrev LB := (Nat × Nat × Nat) × (List (List Nat) → Nat)

def hdS (σ : List (List (List Nat))) : List (List Nat) :=
  match σ with
  | [] => []
  | s :: _ => s

def tlS (σ : List (List (List Nat))) : List (List (List Nat)) :=
  match σ with
  | [] => []
  | _ :: σ => σ

/-- count over all seed lists (one tuple per layer). -/
def cntP : List LB → (List (List (List Nat)) → Nat) → Nat
  | [], P => P []
  | (((p, n, t), _)) :: Ls, P => cntT p n t (fun s => cntP Ls (fun ss => P (s :: ss)))

def totP (Ls : List LB) : Nat := cntP Ls (fun _ => 1)

def orN (a c : Nat) : Nat :=
  match a with
  | 0 => c
  | _ + 1 => 1

/-- 1 if some layer is bad at its seed tuple. -/
def badS : List LB → List (List (List Nat)) → Nat
  | [], _ => 0
  | ((_, b)) :: Ls, σ => orN (b (hdS σ)) (badS Ls (tlS σ))

theorem orN_le (a c : Nat) : orN a c ≤ a + c := by
  cases a with
  | zero => show c ≤ 0 + c; rw [Nat.zero_add]; exact Nat.le_refl c
  | succ a => show 1 ≤ a + 1 + c; exact Nat.le_trans (Nat.succ_le_succ (Nat.zero_le a)) (Nat.le_add_right _ _)

theorem cntT_mul (p n : Nat) : ∀ t (P : List (List Nat) → Nat) (c : Nat),
    cntT p n t (fun s => P s * c) = cntT p n t P * c
  | 0, _, _ => rfl
  | t + 1, P, c => by
    show cntV p n (fun a => cntT p n t (fun as => P (a :: as) * c)) = cntV p n (fun a => cntT p n t (fun as => P (a :: as))) * c
    rw [cntV_congr p n _ _ (fun a => cntT_mul p n t (fun as => P (a :: as)) c)]
    exact cntV_mul p n _ c

theorem cntP_congr : ∀ (Ls : List LB) {P Q : List (List (List Nat)) → Nat}, (∀ σ, P σ = Q σ) → cntP Ls P = cntP Ls Q
  | [], _, _, h => h []
  | (((p, n, t), _)) :: Ls, _, _, h => cntT_congr p n t (fun s => cntP_congr Ls (fun ss => h (s :: ss)))

theorem cntP_mono : ∀ (Ls : List LB) {P Q : List (List (List Nat)) → Nat}, (∀ σ, P σ ≤ Q σ) → cntP Ls P ≤ cntP Ls Q
  | [], _, _, h => h []
  | (((p, n, t), _)) :: Ls, _, _, h => cntT_mono p n t (fun s => cntP_mono Ls (fun ss => h (s :: ss)))

theorem cntP_add : ∀ (Ls : List LB) (P Q : List (List (List Nat)) → Nat),
    cntP Ls (fun σ => P σ + Q σ) = cntP Ls P + cntP Ls Q
  | [], _, _ => rfl
  | (((p, n, t), _)) :: Ls, P, Q => by
    show cntT p n t (fun s => cntP Ls (fun ss => P (s :: ss) + Q (s :: ss))) =
      cntT p n t (fun s => cntP Ls (fun ss => P (s :: ss))) + cntT p n t (fun s => cntP Ls (fun ss => Q (s :: ss)))
    rw [cntT_congr p n t (fun s => cntP_add Ls (fun ss => P (s :: ss)) (fun ss => Q (s :: ss)))]
    exact cntT_add p n t _ _

theorem cntP_mul : ∀ (Ls : List LB) (P : List (List (List Nat)) → Nat) (c : Nat),
    cntP Ls (fun σ => P σ * c) = cntP Ls P * c
  | [], _, _ => rfl
  | (((p, n, t), _)) :: Ls, P, c => by
    show cntT p n t (fun s => cntP Ls (fun ss => P (s :: ss) * c)) = cntT p n t (fun s => cntP Ls (fun ss => P (s :: ss))) * c
    rw [cntT_congr p n t (fun s => cntP_mul Ls (fun ss => P (s :: ss)) c)]
    exact cntT_mul p n t _ c

theorem cntP_const (Ls : List LB) (c : Nat) : cntP Ls (fun _ => c) = totP Ls * c := by
  rw [cntP_congr Ls (fun _ => (Nat.one_mul c).symm)]
  exact cntP_mul Ls (fun _ => 1) c

theorem cntT_const (p n t c : Nat) : cntT p n t (fun _ => c) = p ^ (n * t) * c := by
  rw [cntT_congr p n t (fun _ => (Nat.one_mul c).symm), cntT_mul p n t (fun _ => 1) c, cntT_one]

theorem totP_cons (p n t : Nat) (b : List (List Nat) → Nat) (Ls : List LB) :
    totP (((p, n, t), b) :: Ls) = p ^ (n * t) * totP Ls := cntT_const p n t (totP Ls)

theorem mul_pos' {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := Nat.mul_le_mul ha hb

/-- every layer has p ≥ 1. -/
def PosP : List LB → Prop
  | [] => True
  | (((p, _, _), _)) :: Ls => 0 < p ∧ PosP Ls

theorem totP_pos : ∀ Ls : List LB, PosP Ls → 0 < totP Ls
  | [], _ => Nat.zero_lt_one
  | (((p, n, t), b)) :: Ls, ⟨hp, h⟩ => by
    rw [totP_cons]; exact mul_pos' (pow_pos' hp _) (totP_pos Ls h)

/-- every layer: 2 L · #bad < p^(n t). -/
def Rate (L : Nat) : List LB → Prop
  | [] => True
  | (((p, n, t), b)) :: Ls => 2 * L * cntT p n t b < p ^ (n * t) ∧ Rate L Ls

/-- one layer of the union bound: #bad (cons) ≤ #bad_layer · #all (tail) + p^(n t) · #bad (tail). -/
theorem bad_cons (p n t : Nat) (b : List (List Nat) → Nat) (Ls : List LB) :
    cntP (((p, n, t), b) :: Ls) (badS (((p, n, t), b) :: Ls)) ≤
      cntT p n t b * totP Ls + p ^ (n * t) * cntP Ls (badS Ls) := by
  show cntT p n t (fun s => cntP Ls (fun ss => orN (b s) (badS Ls ss))) ≤ _
  have h1 : cntT p n t (fun s => cntP Ls (fun ss => orN (b s) (badS Ls ss))) ≤
      cntT p n t (fun s => cntP Ls (fun ss => b s + badS Ls ss)) :=
    cntT_mono p n t (fun s => cntP_mono Ls (fun ss => orN_le _ _))
  have h2 : ∀ s, cntP Ls (fun ss => b s + badS Ls ss) = b s * totP Ls + cntP Ls (badS Ls) := fun s => by
    rw [cntP_add Ls (fun _ => b s) (badS Ls), cntP_const, Nat.mul_comm]
  rw [cntT_congr p n t h2, cntT_add, cntT_mul, cntT_const] at h1
  exact h1

theorem bad_le (L : Nat) : ∀ Ls : List LB, PosP Ls → Rate L Ls → 2 * L * cntP Ls (badS Ls) ≤ Ls.length * totP Ls
  | [], _, _ => Nat.le_of_eq (Nat.mul_zero _)
  | (((p, n, t), b)) :: Ls, ⟨hp, hP⟩, ⟨hr, hR⟩ => by
    have ih := bad_le L Ls hP hR
    have hc := bad_cons p n t b Ls
    rw [totP_cons]
    have h3 : 2 * L * cntP (((p, n, t), b) :: Ls) (badS (((p, n, t), b) :: Ls)) ≤
        2 * L * (cntT p n t b * totP Ls + p ^ (n * t) * cntP Ls (badS Ls)) := Nat.mul_le_mul_left _ hc
    have h4 : 2 * L * (cntT p n t b * totP Ls + p ^ (n * t) * cntP Ls (badS Ls)) =
        (2 * L * cntT p n t b) * totP Ls + p ^ (n * t) * (2 * L * cntP Ls (badS Ls)) := by
      generalize cntT p n t b = B at *; generalize totP Ls = T at *; generalize p ^ (n * t) = Q at *
      generalize cntP Ls (badS Ls) = X at *; lib_nat
    have h5 : (2 * L * cntT p n t b) * totP Ls + p ^ (n * t) * (2 * L * cntP Ls (badS Ls)) ≤
        p ^ (n * t) * totP Ls + p ^ (n * t) * (Ls.length * totP Ls) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_of_lt hr)) (Nat.mul_le_mul_left _ ih)
    have h6 : p ^ (n * t) * totP Ls + p ^ (n * t) * (Ls.length * totP Ls) = (Ls.length + 1) * (p ^ (n * t) * totP Ls) := by
      generalize totP Ls = T; generalize p ^ (n * t) = Q; generalize Ls.length = m; lib_nat
    rw [h4] at h3
    rw [h6] at h5
    exact Nat.le_trans h3 h5

theorem bad_lt (L : Nat) (p n t : Nat) (b : List (List Nat) → Nat) (Ls : List LB)
    (hP : PosP (((p, n, t), b) :: Ls)) (hR : Rate L (((p, n, t), b) :: Ls)) :
    2 * L * cntP (((p, n, t), b) :: Ls) (badS (((p, n, t), b) :: Ls)) < (Ls.length + 1) * totP (((p, n, t), b) :: Ls) := by
  have ih := bad_le L Ls hP.2 hR.2
  have hc := bad_cons p n t b Ls
  have hT := totP_pos Ls hP.2
  rw [totP_cons]
  have h3 : 2 * L * cntP (((p, n, t), b) :: Ls) (badS (((p, n, t), b) :: Ls)) ≤
      2 * L * (cntT p n t b * totP Ls + p ^ (n * t) * cntP Ls (badS Ls)) := Nat.mul_le_mul_left _ hc
  have h4 : 2 * L * (cntT p n t b * totP Ls + p ^ (n * t) * cntP Ls (badS Ls)) =
      (2 * L * cntT p n t b) * totP Ls + p ^ (n * t) * (2 * L * cntP Ls (badS Ls)) := by
    generalize cntT p n t b = B at *; generalize totP Ls = T at *; generalize p ^ (n * t) = Q at *
    generalize cntP Ls (badS Ls) = X at *; lib_nat
  have h5 : (2 * L * cntT p n t b) * totP Ls + p ^ (n * t) * (2 * L * cntP Ls (badS Ls)) <
      p ^ (n * t) * totP Ls + p ^ (n * t) * (Ls.length * totP Ls) :=
    Nat.add_lt_add_of_lt_of_le (mul_lt_right hR.1 hT) (Nat.mul_le_mul_left _ ih)
  have h6 : p ^ (n * t) * totP Ls + p ^ (n * t) * (Ls.length * totP Ls) = (Ls.length + 1) * (p ^ (n * t) * totP Ls) := by
    generalize totP Ls = T; generalize p ^ (n * t) = Q; generalize Ls.length = m; lib_nat
  rw [h4] at h3
  rw [h6] at h5
  exact Nat.lt_of_le_of_lt h3 h5

/-- **good_major:** with L = number of layers and every layer at rate 2 L · #bad < p^(n t), fewer than half of the
    seed lists are bad in some layer. -/
theorem good_major_gen (Ls : List LB) (hP : PosP Ls) (hR : Rate Ls.length Ls) :
    2 * cntP Ls (badS Ls) < totP Ls := by
  match Ls, hP, hR with
  | [], _, _ => exact Nat.zero_lt_one
  | (((p, n, t), b)) :: Ls, hP, hR =>
    have h := bad_lt (Ls.length + 1) p n t b Ls hP hR
    have e : 2 * (Ls.length + 1) * cntP (((p, n, t), b) :: Ls) (badS (((p, n, t), b) :: Ls)) =
        (Ls.length + 1) * (2 * cntP (((p, n, t), b) :: Ls) (badS (((p, n, t), b) :: Ls))) := by
      generalize cntP (((p, n, t), b) :: Ls) (badS (((p, n, t), b) :: Ls)) = X; generalize Ls.length = m; lib_nat
    rw [e] at h
    exact lt_of_mul_lt h

/-- **Rate of one layer from AllRare:** 2 L G < p^t gives 2 L · #(some gate bad) < p^(n t). -/
theorem layer_rate {p : Nat} (hp : 0 < p) (n t L : Nat) (Bs : List (List (List Nat) → Nat)) (hr : AllRare p n t Bs)
    (hG : 2 * L * Bs.length < p ^ t) : 2 * L * cntT p n t (anyI Bs) < p ^ (n * t) := by
  have h1 := union_rounds p n t Bs hr
  have h2 : 2 * L * (p ^ t * cntT p n t (anyI Bs)) ≤ 2 * L * (Bs.length * p ^ (n * t)) := Nat.mul_le_mul_left _ h1
  have h3 : 2 * L * Bs.length * p ^ (n * t) < p ^ t * p ^ (n * t) := mul_lt_right hG (pow_pos' hp _)
  have e1 : 2 * L * (p ^ t * cntT p n t (anyI Bs)) = p ^ t * (2 * L * cntT p n t (anyI Bs)) := by
    generalize p ^ t = A; generalize cntT p n t (anyI Bs) = C; lib_nat
  have e2 : 2 * L * (Bs.length * p ^ (n * t)) = 2 * L * Bs.length * p ^ (n * t) := by
    generalize p ^ (n * t) = Q; generalize Bs.length = G; lib_nat
  rw [e1, e2] at h2
  exact lt_of_mul_lt (Nat.lt_of_le_of_lt h2 h3)

end LibAccGoodMajor

#print axioms LibAccGoodMajor.orN_le
#print axioms LibAccGoodMajor.cntT_mul
#print axioms LibAccGoodMajor.cntP_add
#print axioms LibAccGoodMajor.cntP_const
#print axioms LibAccGoodMajor.totP_cons
#print axioms LibAccGoodMajor.totP_pos
#print axioms LibAccGoodMajor.bad_cons
#print axioms LibAccGoodMajor.bad_le
#print axioms LibAccGoodMajor.bad_lt
#print axioms LibAccGoodMajor.good_major_gen
#print axioms LibAccGoodMajor.layer_rate

#print axioms LibAccGoodMajor.cntP_congr
#print axioms LibAccGoodMajor.cntP_mono
#print axioms LibAccGoodMajor.cntP_mul
#print axioms LibAccGoodMajor.cntT_const
#print axioms LibAccGoodMajor.mul_pos'
