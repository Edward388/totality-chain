/-
  T330 piece 3504. found/Pnp3504 -- chain 3, step c5d-13a: value bounds for the maximum and power terms.
  maxNT a b is a choice on bleT a b, so it stays below W when a and b do (vb_maxNT). powNT a e folds multiplication
  by a, starting from 1; after j steps the accumulator is a^j (st_pow). So powNT stays below W when a and e do and
  every power a^j with j at most e is at most M, with 3(6M+2)+2 at most W (vb_powNT).
    * vb_maxNT, st_pow, vb_powNT.
  CIC dependence: none.
-/
import found.Pnp3307
import found.Pnp3163
import found.Pnp3448
import found.Pnp3011
import found.Pnp3002
namespace Found.Pnp3504
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2987 (ren den_ren nrec_congr)
open Found.Pnp3001 (VB)
open Found.Pnp3048 (mulT den_mulT)
open Found.Pnp3046 (maxNT)
open Found.Pnp3306 (wk2 agree_wk2)
open Found.Pnp3307 (powNT pow_nrec)

variable {G : List Ty}

/-- **maximum.** -/
theorem vb_maxNT (M V : Nat) (h8 : 8 <= V) (hM : 6 * M + 2 <= V) (a b : Tm G .nat) (r : Env G) (ha : VB V a r)
    (hb : VB V b r) (haM : Nat.le (den a r) M) (hres : (cV (vc .nat (den (maxNT a b) r))).length <= V) :
    VB V (maxNT a b) r :=
  ⟨hres, Found.Pnp3002.vb_ble M V h8 hM a b r ha hb haM, hb, ha⟩

/-- the accumulator of powNT after j steps. -/
theorem st_pow (a : Tm G .nat) (r : Env G) (j : Nat) :
    nrec (den (G := G) (.succ .zero) r) (fun i acc => den (G := Ty.nat :: Ty.nat :: G) (mulT (.var .z) (ren a wk2))
      (.cons (t := .nat) acc (.cons (t := .nat) i r))) j = Nat.pow (den a r) j :=
  (nrec_congr (1 : Nat) _ (fun _ acc => Nat.mul acc (den a r))
    (fun i acc => (den_mulT (G := Ty.nat :: Ty.nat :: G) (.var .z) (ren a wk2) (Env.cons (t := .nat) acc (Env.cons (t := .nat) i r))).trans
      (congrArg (fun x => Nat.mul acc x)
      (den_ren a wk2 r _ (agree_wk2 (a := .nat) (b := .nat) r acc i)))) j).trans (pow_nrec (den a r) j)

/-- **power.** -/
theorem vb_powNT (M V : Nat) (h3 : 3 * (6 * M + 2) + 2 <= V) (a e : Tm G .nat) (r : Env G) (ha : VB V a r)
    (he : VB V e r) (hp : forall j, Nat.le j (den e r) -> Nat.le (Nat.pow (den a r) j) M) : VB V (powNT a e) r := by
  have hM : 6 * M + 2 <= V := Found.Pnp3159.le3 (6 * M + 2) V h3
  have h1 : Nat.le 1 M := hp 0 (Nat.zero_le _)
  refine ⟨?_, he, ⟨Found.Pnp3002.nb M V hM 1 h1, Found.Pnp3002.nb M V hM 0 (Nat.zero_le M)⟩, fun j hj => ?_⟩
  · exact Eq.mpr (congrArg (fun x : Nat => (cV (vcN x)).length <= V) (Found.Pnp3307.den_powNT a e r))
      (Found.Pnp3002.nb M V hM _ (hp _ (Nat.le_refl _)))
  · have hs := st_pow a r j
    have hjM : Nat.le (Nat.pow (den a r) j) M := hp j (Nat.le_of_lt hj)
    have hj1 : Nat.le (Nat.mul (Nat.pow (den a r) j) (den a r)) M := hp (j + 1) hj
    have hren : VB V (ren a wk2) (Env.cons (t := .nat) (Nat.pow (den a r) j) (Env.cons (t := .nat) j r)) :=
      Found.Pnp3011.vb_ren V a wk2 r _ (agree_wk2 (a := .nat) (b := .nat) r _ j) ha
    have hden : den (ren a wk2) (Env.cons (t := .nat) (Nat.pow (den a r) j) (Env.cons (t := .nat) j r)) = den a r :=
      den_ren a wk2 r _ (agree_wk2 (a := .nat) (b := .nat) r _ j)
    rw [hs]
    exact Found.Pnp3163.vb_mulT M V h3 (.var .z) (ren a wk2) _ (Found.Pnp3002.nb M V hM _ hjM) hren hjM
      (Eq.mpr (congrArg (fun x : Nat => Nat.le (Nat.mul (Nat.pow (den a r) j) x) M) hden) hj1)

end Found.Pnp3504

#print axioms Found.Pnp3504.vb_maxNT
#print axioms Found.Pnp3504.st_pow
#print axioms Found.Pnp3504.vb_powNT
