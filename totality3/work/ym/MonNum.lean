/-
  ym/MonNum — T45, CL1-b3 (Band0, region of BandP, step 47m-15fc): **numbers written as products of powers, and the conditions on the numbers of the cells**.
  y = 1/W and z ≤ 1; the small unit 1/E is y^60 z, so every number is y^a z^b with a, b ≥ 0, and an inequality is an inequality of the exponents.
    m_mul, mono, four    products; larger exponents give smaller numbers; one more power of y pays a factor 4
    cond_c    the condition hc of ym/LatWt.lat with ρ = y^355 z^6 and rr = y^356 z^6
    cond_s    the condition hσ with σ = y^176 z^3
    cond_v    the condition hv with η = 2 y^253 z^4 and v ≥ y^251 z^4
  BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.StpPick
import ym.TorBase

namespace MonNum

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (of_cert)
open LinkIntegral (pwR)
open LinkNear (mn an sb)
open RatPow (o1)
open GridIt (mm)
open TorBase (Bd)

/-- the product of powers -/
def m (y z : Q) (a b : Nat) : Q := ratR.mul (pwR ratR y a) (pwR ratR z b)

theorem pw_ad (x : Q) (a : Nat) : ∀ b, pwR ratR x (a + b) = ratR.mul (pwR ratR x a) (pwR ratR x b)
  | 0 => by
    show pwR ratR x a = ratR.mul (pwR ratR x a) ratR.one
    lib_ring
  | b + 1 => by
    show ratR.mul (pwR ratR x (a + b)) x = ratR.mul (pwR ratR x a) (ratR.mul (pwR ratR x b) x)
    rw [pw_ad x a b]
    lib_ring

theorem pw_dn (x : Q) (x0 : ratO.le ratR.zero x) (x1 : ratO.le x ratR.one) (a : Nat) : ∀ b, ratO.le (pwR ratR x (a + b)) (pwR ratR x a)
  | 0 => ratO.le_refl _
  | b + 1 => by
    have h := pw_dn x x0 x1 a b
    have n := GapIterR.pw_nn x x0 (a + b)
    show ratO.le (ratR.mul (pwR ratR x (a + b)) x) _
    refine of_cert ratR ratO _ _ _ (an (sb h) (mn n (sb x1))) ?_
    generalize pwR ratR x (a + b) = p
    generalize pwR ratR x a = q
    lib_ring

theorem m_mul (y z : Q) (a b c d : Nat) : ratR.mul (m y z a b) (m y z c d) = m y z (a + c) (b + d) := by
  unfold m
  rw [pw_ad, pw_ad]
  lib_ring

section
variable (y z : Q) (y0 : ratO.le ratR.zero y) (z0 : ratO.le ratR.zero z) (z1 : ratO.le z ratR.one)
  (y4 : ratO.le (ratR.add (ratR.add y y) (ratR.add y y)) ratR.one)

include y0 z0 in
theorem nn (a b : Nat) : ratO.le ratR.zero (m y z a b) := mn (GapIterR.pw_nn y y0 a) (GapIterR.pw_nn z z0 b)

include y0 y4 in
theorem y1 : ratO.le y ratR.one := of_cert ratR ratO _ _ _ (an (sb y4) (an y0 (an y0 y0))) (by lib_ring)

include y0 z0 z1 y4 in
/-- larger exponents -/
theorem mono (a b c d : Nat) : ratO.le (m y z (a + c) (b + d)) (m y z a b) :=
  mm _ _ _ _ (GapIterR.pw_nn y y0 _) (GapIterR.pw_nn z z0 _) (pw_dn y y0 (y1 y y0 y4) a c) (pw_dn z z0 z1 b d)

include y0 z0 z1 y4 in
/-- a power of y pays a factor 4 -/
theorem four (a b c d : Nat) : ratO.le (ratR.add (ratR.add (m y z (a + 1 + c) (b + d)) (m y z (a + 1 + c) (b + d))) (ratR.add (m y z (a + 1 + c) (b + d)) (m y z (a + 1 + c) (b + d)))) (m y z a b) := by
  have h := mono y z y0 z0 z1 y4 (a + 1) b c d
  have n := nn y z y0 z0 a b
  refine of_cert ratR ratO _ _ _ (an (an (an (sb h) (sb h)) (an (sb h) (sb h))) (mn n (sb y4))) ?_
  generalize m y z (a + 1 + c) (b + d) = p
  rw [show m y z (a + 1) b = ratR.mul (ratR.mul (pwR ratR y a) y) (pwR ratR z b) from rfl]
  unfold m
  generalize pwR ratR y a = q
  generalize pwR ratR z b = r
  lib_ring

include y0 z0 z1 y4 in
/-- **the condition on the bases** -/
theorem cond_c (c : Q) (hc : ratO.le c (m y z 711 12)) :
    ratO.le (ratR.add c (ratR.mul (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.mul (m y z 356 6) (m y z 356 6))))
      (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.add (m y z 355 6) (ratR.neg (ratR.mul (m y z 356 6) (m y z 356 6)))) (m y z 355 6))) := by
  have e1 : ratR.mul (m y z 355 6) (m y z 355 6) = m y z 710 12 := m_mul y z 355 6 355 6
  have e2 : ratR.mul (m y z 356 6) (m y z 356 6) = m y z 712 12 := m_mul y z 356 6 356 6
  have e3 : ratR.mul (m y z 712 12) (m y z 355 6) = m y z 1067 18 := m_mul y z 712 12 355 6
  have h1 := four y z y0 z0 z1 y4 710 12 0 0
  have h2 := four y z y0 z0 z1 y4 710 12 1 0
  have h3 := mono y z y0 z0 z1 y4 711 12 356 6
  have n := nn y z y0 z0 711 12
  refine Eq.mp (congrArg (ratO.le _) (?_ : ratR.mul (ratR.add ratR.one ratR.one) (ratR.add (ratR.mul (m y z 355 6) (m y z 355 6)) (ratR.neg (ratR.mul (ratR.mul (m y z 356 6) (m y z 356 6)) (m y z 355 6)))) = _)) ?_
  · generalize m y z 355 6 = r
    generalize m y z 356 6 = q
    lib_ring
  rw [e2, e3, e1]
  change ratO.le (ratR.add (ratR.add (m y z 711 12) (m y z 711 12)) (ratR.add (m y z 711 12) (m y z 711 12))) (m y z 710 12) at h1
  change ratO.le (ratR.add (ratR.add (m y z 712 12) (m y z 712 12)) (ratR.add (m y z 712 12) (m y z 712 12))) (m y z 710 12) at h2
  change ratO.le (m y z 1067 18) (m y z 711 12) at h3
  generalize m y z 710 12 = P at h1 h2 ⊢
  generalize m y z 711 12 = A at h1 h3 n hc ⊢
  generalize m y z 712 12 = B at h2 ⊢
  generalize m y z 1067 18 = D at h3 ⊢
  exact of_cert ratR ratO _ _ _ (an (an (an (sb h1) (sb h2)) (an (sb h3) (sb h3))) (an n (sb hc))) (by lib_ring)

include y0 z0 z1 y4 in
/-- **the condition on the distance of the links** -/
theorem cond_s (C : Q) (hC : ratO.le C (m y z 711 12)) :
    ratO.le (ratR.add (ratR.add (ratR.add (ratR.add (ratR.add (ratR.add (m y z 502 8) (m y z 502 8)) (ratR.add (m y z 502 8) (m y z 502 8))) (ratR.add (ratR.add (m y z 502 8) (m y z 502 8)) (ratR.add (m y z 502 8) (m y z 502 8)))) (ratR.add C C))
        (ratR.add (ratR.add (ratR.add (ratR.add (m y z 502 8) (m y z 502 8)) (ratR.add (m y z 502 8) (m y z 502 8))) (ratR.add (ratR.add (m y z 502 8) (m y z 502 8)) (ratR.add (m y z 502 8) (m y z 502 8)))) (ratR.add C C)))
      (ratR.add (ratR.add (ratR.add ratR.zero ratR.zero) (ratR.add (Bd (m y z 355 6) (m y z 356 6)) (Bd (m y z 355 6) (m y z 356 6))))
        (ratR.add (ratR.add ratR.zero ratR.zero) (ratR.add (Bd (m y z 355 6) (m y z 356 6)) (Bd (m y z 355 6) (m y z 356 6)))))) (ratR.mul (m y z 176 3) (m y z 176 3)) := by
  have e0 : ratR.mul (m y z 176 3) (m y z 176 3) = m y z 352 6 := m_mul y z 176 3 176 3
  have e1 : ratR.mul (m y z 355 6) (m y z 355 6) = m y z 710 12 := m_mul y z 355 6 355 6
  have e2 : ratR.mul (m y z 356 6) (m y z 356 6) = m y z 712 12 := m_mul y z 356 6 356 6
  have e3 : ratR.mul (m y z 355 6) (m y z 356 6) = m y z 711 12 := m_mul y z 355 6 356 6
  have eB : Bd (m y z 355 6) (m y z 356 6) = ratR.add (ratR.add (m y z 355 6) (ratR.add (m y z 712 12) (m y z 712 12))) (ratR.add (ratR.add (m y z 710 12) (m y z 710 12)) (ratR.add (ratR.add (ratR.add (m y z 711 12) (m y z 711 12)) (ratR.add (m y z 711 12) (m y z 711 12))) (ratR.add (m y z 712 12) (m y z 712 12)))) := by
    rw [← e1, ← e2, ← e3]
    unfold Bd
    generalize m y z 355 6 = r
    generalize m y z 356 6 = q
    lib_ring
  rw [e0, eB]
  have a1 := four y z y0 z0 z1 y4 352 6 0 0
  have a2 := four y z y0 z0 z1 y4 353 6 1 0
  have a3 := four y z y0 z0 z1 y4 353 6 0 0
  have a4 := four y z y0 z0 z1 y4 354 6 0 0
  have a5 := four y z y0 z0 z1 y4 355 6 0 0
  have a6 := four y z y0 z0 z1 y4 354 6 147 2
  have b1 := mono y z y0 z0 z1 y4 356 6 354 6
  have b2 := mono y z y0 z0 z1 y4 356 6 355 6
  have b3 := mono y z y0 z0 z1 y4 356 6 356 6
  have n0 := nn y z y0 z0 356 6
  have n1 := nn y z y0 z0 353 6
  change ratO.le (ratR.add (ratR.add (m y z 353 6) (m y z 353 6)) (ratR.add (m y z 353 6) (m y z 353 6))) (m y z 352 6) at a1
  change ratO.le (ratR.add (ratR.add (m y z 355 6) (m y z 355 6)) (ratR.add (m y z 355 6) (m y z 355 6))) (m y z 353 6) at a2
  change ratO.le (ratR.add (ratR.add (m y z 354 6) (m y z 354 6)) (ratR.add (m y z 354 6) (m y z 354 6))) (m y z 353 6) at a3
  change ratO.le (ratR.add (ratR.add (m y z 355 6) (m y z 355 6)) (ratR.add (m y z 355 6) (m y z 355 6))) (m y z 354 6) at a4
  change ratO.le (ratR.add (ratR.add (m y z 356 6) (m y z 356 6)) (ratR.add (m y z 356 6) (m y z 356 6))) (m y z 355 6) at a5
  change ratO.le (ratR.add (ratR.add (m y z 502 8) (m y z 502 8)) (ratR.add (m y z 502 8) (m y z 502 8))) (m y z 354 6) at a6
  change ratO.le (m y z 710 12) (m y z 356 6) at b1
  change ratO.le (m y z 711 12) (m y z 356 6) at b2
  change ratO.le (m y z 712 12) (m y z 356 6) at b3
  generalize m y z 352 6 = S at a1 ⊢
  generalize m y z 353 6 = w at a1 a2 a3 n1 ⊢
  generalize m y z 354 6 = v at a3 a4 a6 ⊢
  generalize m y z 355 6 = r at a2 a4 a5 ⊢
  generalize m y z 356 6 = q at a5 b1 b2 b3 n0 ⊢
  generalize m y z 502 8 = u at a6 ⊢
  generalize m y z 710 12 = P at b1 ⊢
  generalize m y z 711 12 = A at b2 hC ⊢
  generalize m y z 712 12 = B at b3 ⊢
  have c1 := sb (ratO.le_trans _ _ _ hC b2)
  have c4 : ∀ x : Q, ratO.le ratR.zero x → ratO.le ratR.zero (ratR.add (ratR.add x x) (ratR.add x x)) := fun x h => an (an h h) (an h h)
  have k3 := c4 _ (sb a5)
  have q4 := c4 _ (c4 _ n0)
  -- 16 u + 4 r + 44 q at most w + w + w
  have g1 : ratO.le ratR.zero (ratR.add w (ratR.neg (ratR.add (ratR.add (ratR.add (ratR.add u u) (ratR.add u u)) (ratR.add (ratR.add u u) (ratR.add u u))) (ratR.add (ratR.add (ratR.add u u) (ratR.add u u)) (ratR.add (ratR.add u u) (ratR.add u u)))))) :=
    of_cert ratR ratO _ _ _ (an (sb a3) (c4 _ (sb a6))) (by lib_ring)
  have g3 : ratO.le ratR.zero (ratR.add w (ratR.neg (ratR.add (ratR.add (ratR.add (ratR.add (ratR.add (ratR.add q q) (ratR.add q q)) (ratR.add (ratR.add q q) (ratR.add q q))) (ratR.add (ratR.add (ratR.add q q) (ratR.add q q)) (ratR.add (ratR.add q q) (ratR.add q q)))) (ratR.add (ratR.add (ratR.add (ratR.add q q) (ratR.add q q)) (ratR.add (ratR.add q q) (ratR.add q q))) (ratR.add (ratR.add (ratR.add q q) (ratR.add q q)) (ratR.add (ratR.add q q) (ratR.add q q))))) (ratR.add (ratR.add (ratR.add (ratR.add q q) (ratR.add q q)) (ratR.add (ratR.add q q) (ratR.add q q))) (ratR.add (ratR.add q q) (ratR.add q q)))))) :=
    of_cert ratR ratO _ _ _ (an (an (sb a3) (c4 _ (sb a4))) (an (c4 _ k3) (an q4 (c4 _ n0)))) (by lib_ring)
  refine of_cert ratR ratO _ _ _ (an (an (an (sb a1) (sb a2)) (an g1 g3)) (an (an (c4 _ (an (sb b1) (sb b1))) (an (c4 _ (c4 _ (sb b2))) (c4 _ c1))) (an (c4 _ (c4 _ (sb b3))) (an n1 (ratO.le_refl _))))) ?_
  lib_ring

include y0 z0 z1 y4 in
/-- **the condition on the near range** -/
theorem cond_v (C v : Q) (hC : ratO.le C (m y z 711 12)) (hv : ratO.le (m y z 251 4) v) :
    ratO.le (ratR.add (ratR.add C C) (ratR.add (ratR.add (ratR.add (ratR.mul (ratR.add (m y z 253 4) (m y z 253 4)) (ratR.add (m y z 253 4) (m y z 253 4))) (ratR.mul (ratR.add (m y z 253 4) (m y z 253 4)) (ratR.add (m y z 253 4) (m y z 253 4)))) (ratR.add C C))
      (ratR.add (ratR.add (ratR.mul (ratR.add (m y z 253 4) (m y z 253 4)) (ratR.add (m y z 253 4) (m y z 253 4))) (ratR.mul (ratR.add (m y z 253 4) (m y z 253 4)) (ratR.add (m y z 253 4) (m y z 253 4)))) (ratR.add C C)))) (ratR.mul v v) := by
  have n := nn y z y0 z0 251 4
  have w := mm _ _ _ _ n (ratO.le_trans _ _ _ n hv) hv hv
  rw [show ratR.mul (m y z 251 4) (m y z 251 4) = m y z 502 8 from m_mul y z 251 4 251 4] at w
  refine ratO.le_trans _ _ _ ?_ w
  have e : ratR.mul (ratR.add (m y z 253 4) (m y z 253 4)) (ratR.add (m y z 253 4) (m y z 253 4)) = ratR.add (ratR.add (m y z 506 8) (m y z 506 8)) (ratR.add (m y z 506 8) (m y z 506 8)) := by
    rw [← show ratR.mul (m y z 253 4) (m y z 253 4) = m y z 506 8 from m_mul y z 253 4 253 4]
    generalize m y z 253 4 = q
    lib_ring
  rw [e]
  have a1 := four y z y0 z0 z1 y4 502 8 0 0
  have a2 := four y z y0 z0 z1 y4 503 8 0 0
  have a3 := four y z y0 z0 z1 y4 504 8 1 0
  have b := ratO.le_trans _ _ _ hC (mono y z y0 z0 z1 y4 504 8 207 4)
  have n2 := nn y z y0 z0 504 8
  have n1 := nn y z y0 z0 503 8
  change ratO.le (ratR.add (ratR.add (m y z 503 8) (m y z 503 8)) (ratR.add (m y z 503 8) (m y z 503 8))) (m y z 502 8) at a1
  change ratO.le (ratR.add (ratR.add (m y z 504 8) (m y z 504 8)) (ratR.add (m y z 504 8) (m y z 504 8))) (m y z 503 8) at a2
  change ratO.le (ratR.add (ratR.add (m y z 506 8) (m y z 506 8)) (ratR.add (m y z 506 8) (m y z 506 8))) (m y z 504 8) at a3
  generalize m y z 502 8 = S at a1 ⊢
  generalize m y z 503 8 = p at a1 a2 n1
  generalize m y z 504 8 = q at a2 a3 b n2
  generalize m y z 506 8 = r at a3 ⊢
  have c4 : ∀ x : Q, ratO.le ratR.zero x → ratO.le ratR.zero (ratR.add (ratR.add x x) (ratR.add x x)) := fun x h => an (an h h) (an h h)
  -- S at least 4 p at least 16 q, 4 q at least 16 r, 6 q at least 6 C
  exact of_cert ratR ratO _ _ _ (an (an (sb a1) (c4 _ (sb a2))) (an (c4 _ (sb a3)) (an (an (c4 _ (sb b)) (an (sb b) (sb b))) (an (c4 _ n2) (an n2 n2))))) (by lib_ring)
end

end MonNum
#print axioms MonNum.pw_ad
#print axioms MonNum.pw_dn
#print axioms MonNum.m_mul
#print axioms MonNum.nn
#print axioms MonNum.y1
#print axioms MonNum.mono
#print axioms MonNum.four
#print axioms MonNum.cond_c
#print axioms MonNum.cond_s
#print axioms MonNum.cond_v
