/-
  lib/acc/AccWeakOr.lean — T46 shared library, P vs NP cell 5' (round 1005, W66small ladder TB1-TB3).
  **Tardos-Barrington Corollary 2 for F_2 and F_3** (Comput. Complexity 7 (1998), original checked): on the cube
  algebra of AccCube1 (multilinear polynomials, x^2 = x), the indicator of the origin has full degree: an element G
  with degLe G D that evaluates to 1 exactly where p 0 = ... = p (n-1) = false has n <= D (delta_deg; induction on n
  through the pair G = G.1 + x_n G.2, the two halves give the indicator and minus the indicator in n variables). Hence
  a polynomial of degree <= d over F_3 whose value differs from its value at the origin at every other point has
  n <= 2d (weak_or_f3, via G = 1 - (P - P(0))^2 and AccALMSol.f3_sq), and over F_2 has n <= d (weak_or_f2, via
  G = 1 - (P - P(0))). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccALMSol
namespace LibAccWeakOr
set_option autoImplicit false
open DetChain
open LibMod (ZN znR)
open LibAccSqZero (Sq sqR cst)
open LibAccCube1 (sq1R ev ev_congr)
open LibAccTopDeg (degLe)
variable {R : Type}

/-- All of p 0, ..., p (n-1) are false. -/
def allF (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => !p n && allF p n

theorem allF_congr (p q : Nat → Bool) : ∀ n, (∀ j, j < n → p j = q j) → allF p n = allF q n
  | 0, _ => rfl
  | n + 1, h => by
    show (!p n && allF p n) = (!q n && allF q n)
    rw [h n (Nat.lt_succ_self n), allF_congr p q n (fun j hj => h j (Nat.lt_succ_of_lt hj))]

theorem allF_spec (p : Nat → Bool) : ∀ n, allF p n = true → ∀ j, j < n → p j = false
  | 0, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | n + 1, h, j, hj => by
    have h' : (!p n && allF p n) = true := h
    cases e : p n
    · rw [e] at h'
      have h2 : allF p n = true := h'
      match Nat.lt_or_ge j n with
      | .inl hl => exact allF_spec p n h2 j hl
      | .inr hg => rw [Nat.le_antisymm (Nat.le_of_lt_succ hj) hg]; exact e
    · rw [e] at h'; exact absurd h' (fun q => Bool.noConfusion q)

/-- **The indicator of the origin has full degree.** If a cube element G of degree <= D evaluates to 1 at the
    points with p 0 = ... = p (n-1) = false and to 0 elsewhere, then n <= D. -/
theorem delta_deg (K : CRing R) (h10 : K.one ≠ K.zero) : ∀ n (G : Sq R n) D, degLe K n G D →
    (∀ p, ev K n G p = cond (allF p n) K.one K.zero) → n ≤ D
  | 0, _, D, _, _ => Nat.zero_le D
  | n + 1, G, D, hd, hev => by
    have c1 : ∀ (p : Nat → Bool) (b : Bool), ev K n G.1 (fun j => cond (Nat.beq j n) b (p j)) = ev K n G.1 p :=
      fun p b => ev_congr K n G.1 _ p (fun j hj => by
        show cond (Nat.beq j n) b (p j) = p j
        rw [LibAccCube1.beq_lt j n hj]; rfl)
    have c2 : ∀ (p : Nat → Bool) (b : Bool), ev K n G.2 (fun j => cond (Nat.beq j n) b (p j)) = ev K n G.2 p :=
      fun p b => ev_congr K n G.2 _ p (fun j hj => by
        show cond (Nat.beq j n) b (p j) = p j
        rw [LibAccCube1.beq_lt j n hj]; rfl)
    have ca : ∀ (p : Nat → Bool) (b : Bool), allF (fun j => cond (Nat.beq j n) b (p j)) n = allF p n :=
      fun p b => allF_congr _ p n (fun j hj => by
        show cond (Nat.beq j n) b (p j) = p j
        rw [LibAccCube1.beq_lt j n hj]; rfl)
    have h1 : ∀ p, ev K n G.1 p = cond (allF p n) K.one K.zero := fun p => by
      have e := hev (fun j => cond (Nat.beq j n) false (p j))
      have lhs : ev K (n + 1) G (fun j => cond (Nat.beq j n) false (p j)) = K.add (ev K n G.1 p) K.zero := by
        show K.add (ev K n G.1 _) (cond (cond (Nat.beq n n) false (p n)) (ev K n G.2 _) K.zero) = _
        rw [LibAccSqZero.beq_self' n, c1]; rfl
      have rhs : allF (fun j => cond (Nat.beq j n) false (p j)) (n + 1) = allF p n := by
        show (!(cond (Nat.beq n n) false (p n)) && allF _ n) = _
        rw [LibAccSqZero.beq_self' n, ca]; rfl
      rw [lhs, rhs] at e
      rw [← e]; lib_ring
    have h2 : ∀ p, ev K n G.2 p = K.neg (cond (allF p n) K.one K.zero) := fun p => by
      have e := hev (fun j => cond (Nat.beq j n) true (p j))
      have lhs : ev K (n + 1) G (fun j => cond (Nat.beq j n) true (p j)) = K.add (ev K n G.1 p) (ev K n G.2 p) := by
        show K.add (ev K n G.1 _) (cond (cond (Nat.beq n n) true (p n)) (ev K n G.2 _) K.zero) = _
        rw [LibAccSqZero.beq_self' n, c1, c2]; rfl
      have rhs : allF (fun j => cond (Nat.beq j n) true (p j)) (n + 1) = false := by
        show (!(cond (Nat.beq n n) true (p n)) && allF _ n) = false
        rw [LibAccSqZero.beq_self' n]; rfl
      rw [lhs, rhs] at e
      rw [← h1 p]; exact LibAccALMSol.neg_unique K _ _ e
    have p0 : allF (fun _ => false) n = true := by
      have : ∀ m, allF (fun _ => false) m = true := fun m => by
        induction m with
        | zero => rfl
        | succ m ih => show (!false && allF (fun _ => false) m) = true; rw [ih]; rfl
      exact this n
    have hd1 : degLe K n G.1 D := hd.1
    match D, hd with
    | 0, hd =>
      have hz : G.2 = (sqR K n).zero := hd.2
      exfalso
      have q := h2 (fun _ => false)
      rw [hz, ← LibAccTopDeg.zero_eq, LibAccCube1.ev_zero, p0] at q
      have q2 : K.zero = K.neg K.one := q
      apply h10
      calc K.one = K.neg (K.neg K.one) := by lib_ring
        _ = K.neg K.zero := by rw [← q2]
        _ = K.zero := by lib_ring
    | d + 1, hd =>
      have hd2 : degLe K n G.2 d := hd.2
      have ih := delta_deg K h10 n ((sq1R K n).neg G.2) d
        (by rw [LibAccALMTop.neg_eq]; exact LibAccALMTop.degLe_neg K n G.2 d hd2)
        (fun p => by
          rw [LibAccALMSol.ev_neg, h2 p]
          generalize cond (allF p n) K.one K.zero = c
          lib_ring)
      exact Nat.succ_le_succ ih

/-- **Cor. 2 of Tardos-Barrington for F_3.** A cube polynomial over F_3 of degree <= d whose value at every point
    with some p j = true (j < n) differs from its value at the origin has n <= 2d. -/
theorem weak_or_f3 (n d : Nat) (P : Sq (ZN 2) n) (hP : degLe (znR 2) n P d)
    (hw : ∀ p, allF p n = false → ev (znR 2) n P p ≠ ev (znR 2) n P (fun _ => false)) : n ≤ d + d := by
  let K := znR 2
  let c := ev K n P (fun _ => false)
  let Q : Sq (ZN 2) n := (sq1R K n).add P (cst K (K.neg c) n)
  let G : Sq (ZN 2) n := (sq1R K n).add (sq1R K n).one ((sq1R K n).neg ((sq1R K n).mul Q Q))
  have hQ : degLe K n Q d := by
    show degLe K n ((sq1R K n).add P (cst K (K.neg c) n)) d
    rw [LibAccTopDeg.add_eq]
    exact LibAccTopDeg.degLe_add K n _ _ d hP (LibAccTopDeg.degLe_mono K n _ 0 d (LibAccALMTop.degLe_cst K _ n) (Nat.zero_le d))
  have hG : degLe K n G (d + d) := by
    show degLe K n ((sq1R K n).add (sq1R K n).one ((sq1R K n).neg ((sq1R K n).mul Q Q))) (d + d)
    rw [LibAccTopDeg.add_eq, LibAccALMTop.neg_eq, LibAccALMTop.one_eq]
    exact LibAccTopDeg.degLe_add K n _ _ (d + d)
      (LibAccTopDeg.degLe_mono K n _ 0 (d + d) (LibAccALMTop.degLe_cst K _ n) (Nat.zero_le _))
      (LibAccALMTop.degLe_neg K n _ (d + d) (LibAccTopDeg.degLe_mul1 K n Q Q d d hQ hQ))
  have h10 : K.one ≠ K.zero := fun e => Nat.noConfusion (congrArg (fun x : ZN 2 => x.val) e)
  apply delta_deg K h10 n G (d + d) hG
  intro p
  have eG : ev K n G p = K.add K.one (K.neg (K.mul (K.add (ev K n P p) (K.neg c)) (K.add (ev K n P p) (K.neg c)))) := by
    show ev K n ((sq1R K n).add (sq1R K n).one ((sq1R K n).neg ((sq1R K n).mul Q Q))) p = _
    rw [LibAccCube1.ev_add, LibAccALMSol.ev_one, LibAccALMSol.ev_neg, LibAccCube1.ev_mul]
    show K.add K.one (K.neg (K.mul (ev K n ((sq1R K n).add P (cst K (K.neg c) n)) p)
      (ev K n ((sq1R K n).add P (cst K (K.neg c) n)) p))) = _
    rw [LibAccCube1.ev_add, LibAccALMSol.ev_cst]
  rw [eG]
  cases ha : allF p n
  · show _ = K.zero
    have hne := hw p ha
    cases hz : LibAccALMSol.dz3 (K.add K.one (K.neg (K.mul (K.add (ev K n P p) (K.neg c)) (K.add (ev K n P p) (K.neg c)))))
    · exfalso
      have y0 := LibAccALMSol.f3_sq _ (LibAccALMSol.dz3_f _ hz)
      exact hne (LibAccALMSol.sub_zero_eq K _ _ y0)
    · exact LibAccALMSol.dz3_t _ hz
  · show _ = K.one
    have hp : ev K n P p = c := ev_congr K n P p (fun _ => false) (allF_spec p n ha)
    rw [hp]; lib_ring

theorem f2_one (y : ZN 1) (h : y ≠ (znR 1).zero) : (znR 1).add (znR 1).one ((znR 1).neg y) = (znR 1).zero := by
  obtain ⟨v, hv⟩ := y
  match v, hv with
  | 0, hv => exact absurd rfl h
  | 1, _ => rfl
  | k + 2, hv => exact absurd hv (fun q => Nat.not_succ_le_zero k (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ q)))

/-- **Cor. 2 of Tardos-Barrington for F_2.** A cube polynomial over F_2 of degree <= d whose value at every point
    other than the origin differs from its value at the origin has n <= d. -/
theorem weak_or_f2 (n d : Nat) (P : Sq (ZN 1) n) (hP : degLe (znR 1) n P d)
    (hw : ∀ p, allF p n = false → ev (znR 1) n P p ≠ ev (znR 1) n P (fun _ => false)) : n ≤ d := by
  let K := znR 1
  let c := ev K n P (fun _ => false)
  let Q : Sq (ZN 1) n := (sq1R K n).add P (cst K (K.neg c) n)
  let G : Sq (ZN 1) n := (sq1R K n).add (sq1R K n).one ((sq1R K n).neg Q)
  have hQ : degLe K n Q d := by
    show degLe K n ((sq1R K n).add P (cst K (K.neg c) n)) d
    rw [LibAccTopDeg.add_eq]
    exact LibAccTopDeg.degLe_add K n _ _ d hP (LibAccTopDeg.degLe_mono K n _ 0 d (LibAccALMTop.degLe_cst K _ n) (Nat.zero_le d))
  have hG : degLe K n G d := by
    show degLe K n ((sq1R K n).add (sq1R K n).one ((sq1R K n).neg Q)) d
    rw [LibAccTopDeg.add_eq, LibAccALMTop.neg_eq, LibAccALMTop.one_eq]
    exact LibAccTopDeg.degLe_add K n _ _ d
      (LibAccTopDeg.degLe_mono K n _ 0 d (LibAccALMTop.degLe_cst K _ n) (Nat.zero_le _))
      (LibAccALMTop.degLe_neg K n _ d hQ)
  have h10 : K.one ≠ K.zero := fun e => Nat.noConfusion (congrArg (fun x : ZN 1 => x.val) e)
  apply delta_deg K h10 n G d hG
  intro p
  have eG : ev K n G p = K.add K.one (K.neg (K.add (ev K n P p) (K.neg c))) := by
    show ev K n ((sq1R K n).add (sq1R K n).one ((sq1R K n).neg Q)) p = _
    rw [LibAccCube1.ev_add, LibAccALMSol.ev_one, LibAccALMSol.ev_neg]
    show K.add K.one (K.neg (ev K n ((sq1R K n).add P (cst K (K.neg c) n)) p)) = _
    rw [LibAccCube1.ev_add, LibAccALMSol.ev_cst]
  rw [eG]
  cases ha : allF p n
  · show _ = K.zero
    have hne := hw p ha
    exact f2_one _ (fun y0 => hne (LibAccALMSol.sub_zero_eq K _ _ y0))
  · show _ = K.one
    have hp : ev K n P p = c := ev_congr K n P p (fun _ => false) (allF_spec p n ha)
    rw [hp]; lib_ring

end LibAccWeakOr

#print axioms LibAccWeakOr.allF
#print axioms LibAccWeakOr.allF_congr
#print axioms LibAccWeakOr.allF_spec
#print axioms LibAccWeakOr.delta_deg
#print axioms LibAccWeakOr.weak_or_f3
#print axioms LibAccWeakOr.f2_one
#print axioms LibAccWeakOr.weak_or_f2
