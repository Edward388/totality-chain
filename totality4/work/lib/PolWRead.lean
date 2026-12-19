/-
  lib/PolWRead.lean — T46 shared library: the coefficients of a normal-form polynomial list are read off from its value
  at the variables of the tower, so a value divisible by c in the tower has every coefficient divisible by c
  (seventh part of path (a) of the open step L-WITTPOLY; lib/TowMonE, lib/PolWNorm, lib/PolWLen).
    coefT_term                      the coefficient of c · X^s
    coefT_eval_notin                a monomial that differs from all of f has coefficient 0 in the value of f
    coef_div                        evalW f = c · w in the tower  ⇒  every coefficient of f is c times an integer
    mul_ediv_succ                   (M+1) q / (M+1) = q in Int, without axioms
    divOK_of                        hence divOK (M+1) f = true
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TowMonE
import lib.PolWNorm
import lib.PolWLen

namespace LibPolWRead
open DetChain LibRing LibZp LibCastZ LibFrobTower LibTowCoef LibTowMon LibTowMonK LibTowMonE LibPolWEval LibPolWTrim
  LibPolWNorm LibPolWLen LibPolWDiv LibNatMod LibMod

variable {k : Nat} (hp : Prime1 (k + 1))

/-- every coefficient is c times an integer. -/
def AllDivN (c : Nat) : PolW → Prop
  | [] => True
  | t :: l => (∃ q : Int, t.2 = Int.ofNat c * q) ∧ AllDivN c l

theorem coefT_term (m : Nat) (t : MonW × Int) (e : Nat → Nat) :
    coefT hp m ((tw hp m).K.mul (intK (tw hp m).K t.2) (monK (tw hp m).K (fun j => vr hp m j) t.1 0)) e =
      t.2 * coefT hp m (monK (tw hp m).K (fun j => vr hp m j) t.1 0) e := by
  rw [intK_castZ, coefT_castZ]

theorem coefT_eval_notin (m : Nat) (s : MonW) (hs : s.length ≤ m) : ∀ f : PolW, NotIn s f → SuppP m f →
    coefT hp m (evalW (tw hp m).K (fun j => vr hp m j) f) (expo s) = 0
  | [], _, _ => coefT_zero hp m _
  | u :: l, hn, hsp => by
    show coefT hp m ((tw hp m).K.add ((tw hp m).K.mul (intK (tw hp m).K u.2) (monK (tw hp m).K (fun j => vr hp m j) u.1 0))
      (evalW (tw hp m).K (fun j => vr hp m j) l)) (expo s) = 0
    rw [coefT_add, coefT_term, coefT_eval_notin m s hs l hn.2 hsp.2]
    match hn.1 with
    | ⟨j, hj⟩ => rw [coefT_mon_diff hp m u.1 s hsp.1 hs j hj]; lib_int

/-- **A value divisible by c in the tower has all coefficients divisible by c.** -/
theorem coef_div (m c : Nat) : ∀ f : PolW, NormP f → SuppP m f → ∀ w : (tw hp m).T,
    evalW (tw hp m).K (fun j => vr hp m j) f = (tw hp m).K.mul (castN (tw hp m).K c) w → AllDivN c f
  | [], _, _, _, _ => trivial
  | t :: l, hn, hsp, w, hw => by
    let K := (tw hp m).K
    let M := monK K (fun j => vr hp m j) t.1 0
    have hval : coefT hp m (evalW K (fun j => vr hp m j) (t :: l)) (expo t.1) =
        coefT hp m (K.mul (castN K c) w) (expo t.1) := congrArg (fun a => coefT hp m a (expo t.1)) hw
    have hev : evalW K (fun j => vr hp m j) (t :: l) = K.add (K.mul (intK K t.2) M) (evalW K (fun j => vr hp m j) l) := rfl
    rw [hev, coefT_add, coefT_term, coefT_mon_same hp m t.1 t.1 hsp.1 (fun _ => rfl),
      coefT_eval_notin hp m t.1 hsp.1 l hn.2.1 hsp.2, coefT_castN] at hval
    have hq : t.2 = Int.ofNat c * coefT hp m w (expo t.1) := by rw [← hval]; lib_int
    refine ⟨⟨_, hq⟩, coef_div m c l hn.2.2 hsp.2 (K.add w (K.neg (K.mul (castZ K (coefT hp m w (expo t.1))) M))) ?_⟩
    have hl : evalW K (fun j => vr hp m j) l = K.add (evalW K (fun j => vr hp m j) (t :: l)) (K.neg (K.mul (intK K t.2) M)) := by
      rw [hev]; generalize K.mul (intK K t.2) M = a; generalize evalW K (fun j => vr hp m j) l = b; lib_ring
    rw [hl, hw, intK_castZ, hq, castZ_mul]
    show K.add (K.mul (castN K c) w) (K.neg (K.mul (K.mul (castN K c) (castZ K _)) M)) = _
    generalize castN K c = a; generalize castZ K (coefT hp m w (expo t.1)) = b; lib_ring

/-! ## Integer division without axioms -/

theorem nat_mul_div (M n : Nat) : (M + 1) * n / (M + 1) = n := by
  rw [div_eq_dv (Nat.succ_pos M)]
  exact (md_unique (Nat.succ_pos M) (by lib_nat : (M + 1) * n = (M + 1) * n + 0)).2

theorem nat_mul_div' (M n : Nat) : ((M + 1) * n + M) / (M + 1) = n := by
  rw [div_eq_dv (Nat.succ_pos M)]
  exact (md_unique (Nat.lt_succ_self M) (by lib_nat : (M + 1) * n + M = (M + 1) * n + M)).2

/-- **(M+1) q / (M+1) = q.** -/
theorem mul_ediv_succ (M : Nat) : ∀ q : Int, (Int.ofNat (M + 1) * q) / Int.ofNat (M + 1) = q
  | Int.ofNat n => by
    show Int.ofNat ((M + 1) * n / (M + 1)) = Int.ofNat n
    rw [nat_mul_div]
  | Int.negSucc n => by
    show Int.negOfNat ((M + 1) * (n + 1)) / Int.ofNat (M + 1) = Int.negSucc n
    rw [show (M + 1) * (n + 1) = ((M + 1) * n + M) + 1 by lib_nat]
    show Int.negSucc (((M + 1) * n + M) / (M + 1)) = Int.negSucc n
    rw [nat_mul_div']

/-- **All coefficients divisible: the division test passes.** -/
theorem divOK_of (M : Nat) : ∀ f : PolW, AllDivN (M + 1) f → divOK (Int.ofNat (M + 1)) f = true
  | [], _ => rfl
  | t :: l, h => by
    have e : decide (t.2 / Int.ofNat (M + 1) * Int.ofNat (M + 1) = t.2) = true := by
      match h.1 with
      | ⟨q, hq⟩ =>
        rw [hq, mul_ediv_succ]
        exact decide_eq_true (by lib_int)
    show (decide (t.2 / Int.ofNat (M + 1) * Int.ofNat (M + 1) = t.2) && divOK (Int.ofNat (M + 1)) l) = true
    rw [e, divOK_of M l h.2]; rfl

end LibPolWRead

#print axioms LibPolWRead.AllDivN
#print axioms LibPolWRead.coefT_term
#print axioms LibPolWRead.coefT_eval_notin
#print axioms LibPolWRead.coef_div
#print axioms LibPolWRead.nat_mul_div
#print axioms LibPolWRead.nat_mul_div'
#print axioms LibPolWRead.mul_ediv_succ
#print axioms LibPolWRead.divOK_of
