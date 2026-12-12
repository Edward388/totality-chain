/-
  lang/TeichN — T49/T54 (step 3): **the Teichmüller character modulo p^N**. ℤ/(M + 1) with M + 1 = p·k (TeichChar2 had k = p),
  lift x = x mod (M + 1), and P = p·1 with P^(N'+1) = 0 (M + 1 | p^(N'+1)):
    red_liftK, red_negK, lift_mulK     the reduction facts of TeichChar2 for any k
    psiN e x = (lift x)^(p^N' · e)
    psiN_mul      ψ(xy) = ψ(x)ψ(y)          (BinomPj: (ab + P u)^(p^N') = (ab)^(p^N') + P^(N'+1) c)
    red_psiN      red ψ_e(x) = x^e          (Fermat)
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.TeichChar2
import lang.BinomPj

namespace TeichN

open ZMod YMChain FiniteRecChain Frobenius

variable (J M k : Nat) (hk : M + 1 = (J + 1 + 1) * k)

include hk in
theorem red_liftK (x : Zp (J + 1)) : RedP2.red J M (TeichChar.lift J M x) = x := by
  show mk (J + 1) (md M x.val) = x
  have e : mk (J + 1) (md M x.val) = mk (J + 1) x.val := Subtype.ext (RedP2.mdmd J M k hk x.val)
  rw [e, mk_val]

include hk in
theorem red_negK (y : Zp M) : RedP2.red J M ((ring M).neg y) = (ring (J + 1)).neg (RedP2.red J M y) := by
  have h0 := RedP2.red_add J M k hk y ((ring M).neg y)
  rw [show (ring M).add y ((ring M).neg y) = (ring M).zero by lib_ring, RedP2.red_zero J M k hk] at h0
  calc RedP2.red J M ((ring M).neg y)
      = (ring (J + 1)).add ((ring (J + 1)).add (RedP2.red J M y) (RedP2.red J M ((ring M).neg y))) ((ring (J + 1)).neg (RedP2.red J M y)) := by lib_ring
    _ = (ring (J + 1)).add (ring (J + 1)).zero ((ring (J + 1)).neg (RedP2.red J M y)) := by rw [h0]
    _ = _ := by lib_ring

include hk in
theorem lift_mulK (x y : Zp (J + 1)) :
    ∃ u, TeichChar.lift J M ((ring (J + 1)).mul x y) = (ring M).add ((ring M).mul (TeichChar.lift J M x) (TeichChar.lift J M y))
      ((ring M).mul (nsm (ring M) (J + 1 + 1) (ring M).one) u) := by
  have hr : RedP2.red J M ((ring M).add (TeichChar.lift J M ((ring (J + 1)).mul x y))
      ((ring M).neg ((ring M).mul (TeichChar.lift J M x) (TeichChar.lift J M y)))) = (ring (J + 1)).zero := by
    rw [RedP2.red_add J M k hk, red_negK J M k hk, RedP2.red_mul J M k hk, red_liftK J M k hk, red_liftK J M k hk,
      red_liftK J M k hk]
    lib_ring
  obtain ⟨u, hu⟩ := RedP2.red_ker J M _ hr
  exact ⟨u, by
    calc TeichChar.lift J M ((ring (J + 1)).mul x y)
        = (ring M).add ((ring M).mul (TeichChar.lift J M x) (TeichChar.lift J M y))
            ((ring M).add (TeichChar.lift J M ((ring (J + 1)).mul x y))
              ((ring M).neg ((ring M).mul (TeichChar.lift J M x) (TeichChar.lift J M y)))) := by lib_ring
      _ = _ := by rw [hu]⟩

/-- ψ_e(x) = (lift x)^(p^N' e). -/
def psiN (N' e : Nat) (x : Zp (J + 1)) : Zp M := pw (ring M) (pw (ring M) (TeichChar.lift J M x) ((J + 1 + 1) ^ N')) e

include hk in
/-- **ψ is multiplicative modulo p^N** when P^(N'+1) = 0. -/
theorem psiN_mul (N' : Nat) (hN : pw (ring M) (nsm (ring M) (J + 1 + 1) (ring M).one) (N' + 1) = (ring M).zero) (e : Nat)
    (x y : Zp (J + 1)) : psiN J M N' e ((ring (J + 1)).mul x y) = (ring M).mul (psiN J M N' e x) (psiN J M N' e y) := by
  obtain ⟨u, hu⟩ := lift_mulK J M k hk x y
  obtain ⟨c, hc⟩ := BinomP.pow_lift_iter (ring M) (J + 1) 0
    ((ring M).mul (TeichChar.lift J M x) (TeichChar.lift J M y)) u N'
  unfold psiN
  rw [hu, show (ring M).mul (nsm (ring M) (J + 1 + 1) (ring M).one) u =
      (ring M).mul (pw (ring M) (nsm (ring M) (J + 1 + 1) (ring M).one) (0 + 1)) u by
        show _ = (ring M).mul ((ring M).mul (ring M).one (nsm (ring M) (J + 1 + 1) (ring M).one)) u; lib_ring,
    hc, show 0 + 1 + N' = N' + 1 by lib_nat, hN,
    show (ring M).add (pw (ring M) ((ring M).mul (TeichChar.lift J M x) (TeichChar.lift J M y)) ((J + 1 + 1) ^ N'))
        ((ring M).mul (ring M).zero c) = pw (ring M) ((ring M).mul (TeichChar.lift J M x) (TeichChar.lift J M y)) ((J + 1 + 1) ^ N') by lib_ring,
    Frobenius.pw_mul, Frobenius.pw_mul]

include hk in
/-- **red ψ_e(x) = x^e**. -/
theorem red_psiN (hpr : ∀ d, FTAChain.Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (N' e : Nat) (x : Zp (J + 1)) :
    RedP2.red J M (psiN J M N' e x) = pw (ring (J + 1)) x e := by
  have hf : ∀ n : Nat, pw (ring (J + 1)) x ((J + 1 + 1) ^ n) = x := fun n => by
    induction n with
    | zero => show (ring (J + 1)).mul (ring (J + 1)).one x = x; lib_ring
    | succ n ih =>
      rw [show (J + 1 + 1) ^ (n + 1) = (J + 1 + 1) ^ n * (J + 1 + 1) from rfl, ← TwoPower.pwpow, ih]
      exact ZMod.fermat J hpr x
  unfold psiN
  rw [TeichRoot.map_pw (ring M) (ring (J + 1)) (RedP2.red J M) (RedP2.red_mul J M k hk) (RedP2.red_one J M k hk),
    TeichRoot.map_pw (ring M) (ring (J + 1)) (RedP2.red J M) (RedP2.red_mul J M k hk) (RedP2.red_one J M k hk),
    red_liftK J M k hk, hf N']

end TeichN

#print axioms TeichN.red_liftK
#print axioms TeichN.red_negK
#print axioms TeichN.lift_mulK
#print axioms TeichN.psiN_mul
#print axioms TeichN.red_psiN
