/-
  lang/TeichChar2 — T54, cycle 829 (concrete ι₂, part 2): **the Teichmüller character modulo p²** (M + 1 = p², p = J + 2):
    lift x = x.val in ℤ/p²;   red(lift x) = x;   lift(xy) = lift x · lift y + P u
    ψ_e(x) = ((lift x)^p)^e   is multiplicative, ψ_e(1) = 1, ψ_e(0) = 0 (e ≥ 1), and red(ψ_e x) = x^e (Fermat).
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.TeichChar
import lib.RingTac

namespace TeichChar

open ZMod Frobenius

variable (J M : Nat) (hpr : ∀ d, FTAChain.Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1)
  (hM : M + 1 = (J + 1 + 1) * (J + 1 + 1))

def lift (x : Zp (J + 1)) : Zp M := mk M x.val

include hM in
theorem red_lift (x : Zp (J + 1)) : RedP2.red J M (lift J M x) = x := by
  show mk (J + 1) (md M x.val) = x
  have e : mk (J + 1) (md M x.val) = mk (J + 1) x.val := Subtype.ext (RedP2.mdmd J M (J + 1 + 1) hM x.val)
  rw [e, mk_val]

include hM in
theorem red_neg (y : Zp M) : RedP2.red J M ((ring M).neg y) = (ring (J + 1)).neg (RedP2.red J M y) := by
  have h0 := RedP2.red_add J M (J + 1 + 1) hM y ((ring M).neg y)
  rw [show (ring M).add y ((ring M).neg y) = (ring M).zero by lib_ring, RedP2.red_zero J M (J + 1 + 1) hM] at h0
  calc RedP2.red J M ((ring M).neg y)
      = (ring (J + 1)).add (ring (J + 1)).zero ((ring (J + 1)).neg (RedP2.red J M y)) := by rw [h0]; lib_ring
    _ = _ := by lib_ring

include hM in
theorem lift_mul (x y : Zp (J + 1)) :
    ∃ u, lift J M ((ring (J + 1)).mul x y) = (ring M).add ((ring M).mul (lift J M x) (lift J M y))
      ((ring M).mul (nsm (ring M) (J + 1 + 1) (ring M).one) u) := by
  have hr : RedP2.red J M ((ring M).add (lift J M ((ring (J + 1)).mul x y)) ((ring M).neg ((ring M).mul (lift J M x) (lift J M y)))) =
      (ring (J + 1)).zero := by
    rw [RedP2.red_add J M (J + 1 + 1) hM, red_neg J M hM, RedP2.red_mul J M (J + 1 + 1) hM, red_lift J M hM, red_lift J M hM,
      red_lift J M hM]
    lib_ring
  obtain ⟨u, hu⟩ := RedP2.red_ker J M _ hr
  exact ⟨u, by
    calc lift J M ((ring (J + 1)).mul x y)
        = (ring M).add ((ring M).mul (lift J M x) (lift J M y))
            ((ring M).add (lift J M ((ring (J + 1)).mul x y)) ((ring M).neg ((ring M).mul (lift J M x) (lift J M y)))) := by lib_ring
      _ = _ := by rw [hu]⟩

/-- the Teichmüller character ψ_e(x) = ((lift x)^p)^e. -/
def psi (e : Nat) (x : Zp (J + 1)) : Zp M := pw (ring M) (pw (ring M) (lift J M x) (J + 1 + 1)) e

include hM in
theorem psi_mul (e : Nat) (x y : Zp (J + 1)) :
    psi J M e ((ring (J + 1)).mul x y) = (ring M).mul (psi J M e x) (psi J M e y) := by
  obtain ⟨u, hu⟩ := lift_mul J M hM x y
  unfold psi
  rw [hu, pow_p_kill (ring M) (J + 1) (RedP2.P_sq J M hM), pw_mul (ring M), pw_mul (ring M)]

include hpr hM in
theorem red_psi (e : Nat) (x : Zp (J + 1)) : RedP2.red J M (psi J M e x) = pw (ring (J + 1)) x e := by
  unfold psi
  rw [TeichRoot.map_pw (ring M) (ring (J + 1)) (RedP2.red J M) (RedP2.red_mul J M (J + 1 + 1) hM) (RedP2.red_one J M (J + 1 + 1) hM),
    TeichRoot.map_pw (ring M) (ring (J + 1)) (RedP2.red J M) (RedP2.red_mul J M (J + 1 + 1) hM) (RedP2.red_one J M (J + 1 + 1) hM),
    red_lift J M hM, fermat J hpr x]

theorem lift_one : lift J M (ring (J + 1)).one = (ring M).one := Subtype.ext (by
  show md M (md (J + 1) 1) = md M 1
  rw [md_small (J + 1) 1 (Nat.succ_lt_succ (Nat.zero_lt_succ J))])

theorem psi_one (e : Nat) : psi J M e (ring (J + 1)).one = (ring M).one := by
  unfold psi
  rw [lift_one, RootAll.pw_one, RootAll.pw_one]

theorem psi_zero (e : Nat) : psi J M (e + 1) (ring (J + 1)).zero = (ring M).zero := by
  unfold psi
  have h0 : lift J M (ring (J + 1)).zero = (ring M).zero := rfl
  rw [h0, HasseCM.pw_zero_succ (ring M) (J + 1), HasseCM.pw_zero_succ (ring M) e]

include hM in
/-- ψ_e(x^k) = ψ_e(x)^k. -/
theorem psi_pw (e : Nat) (x : Zp (J + 1)) : ∀ k : Nat, psi J M e (pw (ring (J + 1)) x k) = pw (ring M) (psi J M e x) k
  | 0 => psi_one J M e
  | k + 1 => by
    show psi J M e ((ring (J + 1)).mul (pw (ring (J + 1)) x k) x) = (ring M).mul (pw (ring M) (psi J M e x) k) (psi J M e x)
    rw [psi_mul J M hM, psi_pw e x k]

end TeichChar

#print axioms TeichChar.red_lift
#print axioms TeichChar.red_neg
#print axioms TeichChar.lift_mul
#print axioms TeichChar.psi_mul
#print axioms TeichChar.red_psi
#print axioms TeichChar.lift_one
#print axioms TeichChar.psi_one
#print axioms TeichChar.psi_zero
#print axioms TeichChar.psi_pw
