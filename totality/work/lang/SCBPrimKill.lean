/-
  lang/SCBPrimKill — SC_MAP step S11-B5h: Λ kills the primitive vectors of the Lefschetz decomposition (so the
  strings of lang/SCBLefDec are the strings of lang/SCBString). In the graded model of lang/SCBLamHL with
  [L, Λ] = H, H = e − N on weight e, iterating the commutator gives, for v of weight e,
      L^(j+1) Λ v − Λ L^(j+1) v = d_j L^j v,   d_0 = e − N,   d_(j+1) = d_j + (e + 2(j + 1) − N)     (comm_it).
  If p has weight m + 2 with m + 2 + k = N and L^(k+1) p = 0 (primitive), then L^(k+2) Λ p = Λ L^(k+2) p = 0, and
  hard Lefschetz injectivity on weight m (the hypothesis inj of lang/SCBLamHL.kill, no sorry) gives Λ p = 0
  (prim_kill).
    dS, comm_it, prim_kill
  Lean 4 core plus lang/SCBLamHL; proofs by hand (lib_int), no axioms.
-/
import lang.SCBLamHL
import lib.IntRing

namespace SCBPrimKill

open SCBLamHL

/-- d_j. -/
def dS (e N : Int) : Nat → Int
  | 0 => e - N
  | j + 1 => dS e N j + (e + 2 * (Int.ofNat j + 1) - N)

/-- **L^(j+1) Λ v − Λ L^(j+1) v = d_j L^j v.** -/
theorem comm_it {I : Type} (wt : I → Nat) (N : Nat) (L Λ H : (I → Int) → I → Int) (hL : Lin L)
    (hadd : ∀ (a b : I → Int) i, L (fun t => a t + b t) i = L a i + L b i)
    (hsm : ∀ (c : Int) (v : I → Int) i, L (fun j => c * v j) i = c * L v i)
    (hLw : ∀ e (v : I → Int), Hom wt e v → Hom wt (e + 2) (L v))
    (hc : ∀ v i, L (Λ v) i - Λ (L v) i = H v i)
    (hH : ∀ e (v : I → Int), Hom wt e v → ∀ i, H v i = (Int.ofNat e - Int.ofNat N) * v i)
    (e : Nat) (v : I → Int) (hv : Hom wt e v) :
    ∀ j i, it L (j + 1) (Λ v) i - Λ (it L (j + 1) v) i = dS (Int.ofNat e) (Int.ofNat N) j * it L j v i
  | 0, i => by
    show L (Λ v) i - Λ (L v) i = (Int.ofNat e - Int.ofNat N) * v i
    rw [← hH e v hv i]
    exact hc v i
  | j + 1, i => by
    have ih := comm_it wt N L Λ H hL hadd hsm hLw hc hH e v hv j
    have a1 : L (it L (j + 1) (Λ v)) i
        = L (fun t => Λ (it L (j + 1) v) t + dS (Int.ofNat e) (Int.ofNat N) j * it L j v t) i :=
      hL.ext _ _ (fun t => by
        rw [← ih t]
        lib_int) i
    have c := hc (it L (j + 1) v) i
    have h4 : Int.ofNat (e + (j + 1) + (j + 1)) = Int.ofNat e + (Int.ofNat j + 1) + (Int.ofNat j + 1) := rfl
    rw [hH _ _ (it_hom wt L hLw (j + 1) e v hv) i, h4] at c
    show L (it L (j + 1) (Λ v)) i - Λ (L (it L (j + 1) v)) i
      = (dS (Int.ofNat e) (Int.ofNat N) j + (Int.ofNat e + 2 * (Int.ofNat j + 1) - Int.ofNat N)) * L (it L j v) i
    have a2 : L (fun t => Λ (it L (j + 1) v) t + dS (Int.ofNat e) (Int.ofNat N) j * it L j v t) i
        = L (Λ (it L (j + 1) v)) i + dS (Int.ofNat e) (Int.ofNat N) j * L (it L j v) i := by
      rw [hadd (Λ (it L (j + 1) v)) (fun t => dS (Int.ofNat e) (Int.ofNat N) j * it L j v t) i, hsm]
    rw [a1, a2]
    have hx : L (Λ (it L (j + 1) v)) i
        = (L (Λ (it L (j + 1) v)) i - Λ (L (it L (j + 1) v)) i) + Λ (L (it L (j + 1) v)) i := by lib_int
    rw [hx, c]
    show (Int.ofNat e + (Int.ofNat j + 1) + (Int.ofNat j + 1) - Int.ofNat N) * L (it L j v) i
        + Λ (L (it L (j + 1) v)) i + dS (Int.ofNat e) (Int.ofNat N) j * L (it L j v) i
        - Λ (L (it L (j + 1) v)) i
      = (dS (Int.ofNat e) (Int.ofNat N) j + (Int.ofNat e + 2 * (Int.ofNat j + 1) - Int.ofNat N)) * L (it L j v) i
    lib_int

/-- **Λ kills a primitive vector (hard Lefschetz injectivity as a hypothesis).** -/
theorem prim_kill {I : Type} (wt : I → Nat) (N : Nat) (L Λ H : (I → Int) → I → Int) (hL : Lin L)
    (hadd : ∀ (a b : I → Int) i, L (fun t => a t + b t) i = L a i + L b i)
    (hsm : ∀ (c : Int) (v : I → Int) i, L (fun j => c * v j) i = c * L v i)
    (hLw : ∀ e (v : I → Int), Hom wt e v → Hom wt (e + 2) (L v))
    (hc : ∀ v i, L (Λ v) i - Λ (L v) i = H v i)
    (hH : ∀ e (v : I → Int), Hom wt e v → ∀ i, H v i = (Int.ofNat e - Int.ofNat N) * v i)
    (hΛ : Lin Λ) (hΛw : ∀ e (v : I → Int), Hom wt (e + 2) v → Hom wt e (Λ v))
    (inj : ∀ m k, m + k = N → ∀ v : I → Int, Hom wt m v → Z (it L k v) → Z v)
    (m k : Nat) (hN : m + (k + 1 + 1) = N) (p : I → Int) (hp : Hom wt (m + 2) p) (hprim : Z (it L (k + 1) p)) :
    Z (Λ p) := by
  apply inj m (k + 1 + 1) hN (Λ p) (hΛw m p hp)
  intro i
  have c := comm_it wt N L Λ H hL hadd hsm hLw hc hH (m + 2) p hp (k + 1) i
  have z1 : Z (L (it L (k + 1) p)) := zero_map L hL _ hprim
  have z2 : Λ (L (it L (k + 1) p)) i = 0 := zero_map Λ hΛ _ z1 i
  have z3 : it L (k + 1) p i = 0 := hprim i
  show it L (k + 1 + 1) (Λ p) i = 0
  have hx : it L (k + 1 + 1) (Λ p) i
      = (it L (k + 1 + 1) (Λ p) i - Λ (it L (k + 1 + 1) p) i) + Λ (it L (k + 1 + 1) p) i := by lib_int
  rw [hx, c]
  show dS (Int.ofNat (m + 2)) (Int.ofNat N) (k + 1) * it L (k + 1) p i + Λ (L (it L (k + 1) p)) i = 0
  rw [z2, z3]
  lib_int

end SCBPrimKill

#print axioms SCBPrimKill.dS
#print axioms SCBPrimKill.comm_it
#print axioms SCBPrimKill.prim_kill
