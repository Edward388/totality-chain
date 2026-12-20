/-
  lang/SCBString — SC_MAP step S11-B5g: the eigenvalues of Λ L on a Lefschetz string (towards the hypothesis hstr of
  lang/SCBSep.lefB_of_lam). In the graded model of lang/SCBLamHL (weights wt, L of weight 2), let Λ be additive
  with [L, Λ] = H, where H is multiplication by e − N on weight e (the sl_2 relation; hard Lefschetz itself is not
  used here), and let p have weight m with Λ p = 0 (the primitive vectors of lang/SCBLefDec). Then on the string
  p, L p, L^2 p, … one has
      Λ L^(r+1) p = c_r L^r p,   c_0 = N − m,   c_(r+1) = c_r + (N − m − 2(r + 1))                  (lam_string)
  and c_r = (r + 1)(k − r) when N = m + k (cS_closed), so Λ L acts on L^r p by (r + 1)(k − r).
    cS, cS_closed, lam_string, lamL_string
  Lean 4 core plus lang/SCBLamHL; proofs by hand (lib_int), no axioms.
-/
import lang.SCBLamHL
import lib.IntRing

namespace SCBString

open SCBLamHL

/-- c_r. -/
def cS (m N : Int) : Nat → Int
  | 0 => N - m
  | r + 1 => cS m N r + (N - m - 2 * (Int.ofNat r + 1))

theorem cS_closed (m k : Int) : ∀ r : Nat, cS m (m + k) r = (Int.ofNat r + 1) * (k - Int.ofNat r)
  | 0 => by
    show m + k - m = ((0 : Int) + 1) * (k - 0)
    lib_int
  | r + 1 => by
    show cS m (m + k) r + (m + k - m - 2 * (Int.ofNat r + 1)) = (Int.ofNat r + 1 + 1) * (k - (Int.ofNat r + 1))
    rw [cS_closed m k r]
    lib_int

/-- **Λ L^(r+1) p = c_r L^r p for a vector p of weight m killed by Λ.** -/
theorem lam_string {I : Type} (wt : I → Nat) (N m : Nat) (L Λ H : (I → Int) → I → Int) (hL : Lin L)
    (hsm : ∀ (c : Int) (v : I → Int) i, L (fun j => c * v j) i = c * L v i)
    (hLw : ∀ e (v : I → Int), Hom wt e v → Hom wt (e + 2) (L v))
    (hc : ∀ v i, L (Λ v) i - Λ (L v) i = H v i)
    (hH : ∀ e (v : I → Int), Hom wt e v → ∀ i, H v i = (Int.ofNat e - Int.ofNat N) * v i)
    (p : I → Int) (hp : Hom wt m p) (hΛp : Z (Λ p)) :
    ∀ r i, Λ (it L (r + 1) p) i = cS (Int.ofNat m) (Int.ofNat N) r * it L r p i
  | 0, i => by
    have e1 := hc p i
    have e2 : L (Λ p) i = 0 := zero_map L hL _ hΛp i
    have e3 := hH m p hp i
    rw [e2, e3] at e1
    show Λ (L p) i = (Int.ofNat N - Int.ofNat m) * p i
    have e4 : Λ (L p) i = 0 - (0 - Λ (L p) i) := by lib_int
    rw [e4, e1]
    lib_int
  | r + 1, i => by
    have ih := lam_string wt N m L Λ H hL hsm hLw hc hH p hp hΛp r
    have e1 := hc (it L (r + 1) p) i
    have e2 : L (Λ (it L (r + 1) p)) i = cS (Int.ofNat m) (Int.ofNat N) r * it L (r + 1) p i := by
      rw [hL.ext _ (fun j => cS (Int.ofNat m) (Int.ofNat N) r * it L r p j) (fun j => ih j) i]
      exact hsm _ _ i
    have e3 := hH _ _ (it_hom wt L hLw (r + 1) m p hp) i
    have h4 : Int.ofNat (m + (r + 1) + (r + 1)) = Int.ofNat m + (Int.ofNat r + 1) + (Int.ofNat r + 1) := rfl
    rw [e2, e3, h4] at e1
    show Λ (L (it L (r + 1) p)) i =
      (cS (Int.ofNat m) (Int.ofNat N) r + (Int.ofNat N - Int.ofNat m - 2 * (Int.ofNat r + 1))) * it L (r + 1) p i
    have e5 : Λ (L (it L (r + 1) p)) i = cS (Int.ofNat m) (Int.ofNat N) r * it L (r + 1) p i -
        (cS (Int.ofNat m) (Int.ofNat N) r * it L (r + 1) p i - Λ (L (it L (r + 1) p)) i) := by lib_int
    rw [e5, e1]
    lib_int

/-- **Λ L acts on L^r p by (r + 1)(k − r) when N = m + k.** -/
theorem lamL_string {I : Type} (wt : I → Nat) (m k : Nat) (L Λ H : (I → Int) → I → Int) (hL : Lin L)
    (hsm : ∀ (c : Int) (v : I → Int) i, L (fun j => c * v j) i = c * L v i)
    (hLw : ∀ e (v : I → Int), Hom wt e v → Hom wt (e + 2) (L v))
    (hc : ∀ v i, L (Λ v) i - Λ (L v) i = H v i)
    (hH : ∀ e (v : I → Int), Hom wt e v → ∀ i, H v i = (Int.ofNat e - Int.ofNat (m + k)) * v i)
    (p : I → Int) (hp : Hom wt m p) (hΛp : Z (Λ p)) (r : Nat) (i : I) :
    Λ (L (it L r p)) i = (Int.ofNat r + 1) * (Int.ofNat k - Int.ofNat r) * it L r p i := by
  rw [← cS_closed (Int.ofNat m) (Int.ofNat k) r]
  exact lam_string wt (m + k) m L Λ H hL hsm hLw hc hH p hp hΛp r i

end SCBString

#print axioms SCBString.cS
#print axioms SCBString.cS_closed
#print axioms SCBString.lam_string
#print axioms SCBString.lamL_string
