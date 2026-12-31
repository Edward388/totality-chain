/-
  lib/AHeckeJ.lean — T46 shared library (G2517, for agent1 (CM forms of weight j + 1, the pieces of Sym^k)):
  the coefficients of the Hecke character ψ^j (β ↦ β^j on normalized β):
    sumPow        Σ_{β ∈ L} β^j
    aJ            aJ k e j n = Σ_{N β = n, β normalized} β^j
    aJ_one        j = 1 gives LibASum.aS
    aJ_split      split p = N π, π normalized:  aJ(p) = (π^j + π̄^j, 0) = (W_j(aZ(p), p), 0)
    aJ_inert      inert q:  aJ(q) = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASymCM
import lib.InertA

namespace LibAHeckeJ
open LibInt LibGcd LibNormPiA LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibNrmDec LibNormList
  LibNormSplit LibASum LibHeckeS LibInertA LibFactorStrict LibPiDvd

def sumPow (K : Int) (j : Nat) : List (Int × Int) → Int × Int
  | [] => (0, 0)
  | g :: L => add (pw K g j) (sumPow K j L)

def aJ (k e j n : Nat) : Int × Int := sumPow ((k + 2 : Nat) : Int) j (nrmL k e n)

theorem pw_one (K : Int) : ∀ g : Int × Int, pw K g 1 = g
  | (a, b) => by
    show ((mulA K a b 1 0, mulB K a b 1 0) : Int × Int) = (a, b)
    unfold mulA mulB
    exact pair_eq (by lib_int) (by lib_int)

theorem sumPow_one (K : Int) : ∀ L, sumPow K 1 L = sumL L
  | [] => rfl
  | g :: L => by
    show add (pw K g 1) (sumPow K 1 L) = add g (sumL L)
    rw [pw_one, sumPow_one K L]

theorem aJ_one (k e n : Nat) : aJ k e 1 n = aS k e n := sumPow_one _ _

theorem add_comm' : ∀ a b : Int × Int, add a b = add b a
  | (a1, a2), (b1, b2) => by
    show ((a1 + b1, a2 + b2) : Int × Int) = (b1 + a1, b2 + a2)
    exact pair_eq (by lib_int) (by lib_int)

theorem add_zero' : ∀ a : Int × Int, add a (0, 0) = a
  | (a1, a2) => by
    show ((a1 + 0, a2 + 0) : Int × Int) = (a1, a2)
    exact pair_eq (by lib_int) (by lib_int)

/-- **aJ(p) = π^j + π̄^j at a split prime.** -/
theorem aJ_split (k e j : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp1 : 1 < p) (hpd : p ≠ e + 1) (x y : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (hπ : Nrm (e + 1) ((k + 2 : Nat) : Int) (x, y)) :
    aJ k e j p = (lucas (2 * x + y) (p : Int) j, 0) := by
  have hd : ¬ IDv (p : Int) (4 * ((k + 2 : Nat) : Int) - 1) := by
    rw [hK]; exact p_ndvd_d (prime_of_table h1 hp) hp1 hpd
  have hne := split_ne hP hp1 _ x y hd hxy
  have hm : ∀ g, g ∈ nrmL k e p ↔ (g = (x, y) ∨ g = cj (x, y)) := fun g => by
    refine (nrmL_iff k e p g).trans ⟨fun ⟨hg1, hg2⟩ => split_two k e h1 hp hn hpm hK hP hp1 x y hxy hπ g hg1 hg2, ?_⟩
    intro h
    cases h with
    | inl e1 => rw [e1]; exact ⟨hxy, hπ⟩
    | inr e2 => rw [e2]; exact ⟨(norm_cj _ x y).trans hxy, nrm_cj _ hK (x, y) hπ⟩
  rw [← hxy, ← T_int]
  show sumPow _ j (nrmL k e p) = _
  cases pair_list _ _ hne _ (nd_nrmL k e p) hm with
  | inl e1 =>
    rw [e1]
    show add (pw _ (x, y) j) (add (pw _ (cj (x, y)) j) (0, 0)) = _
    rw [add_zero']
  | inr e2 =>
    rw [e2]
    show add (pw _ (cj (x, y)) j) (add (pw _ (x, y) j) (0, 0)) = _
    rw [add_zero', add_comm']

/-- **aJ(q) = 0 at an inert prime.** -/
theorem aJ_inert (k e j q : Nat) (h1 : 1 < q) (hI : Inert ((k + 2 : Nat) : Int) q) : aJ k e j q = (0, 0) := by
  have : nrmL k e q = [] := nil_of_empty _ (fun g hg => by
    obtain ⟨x, y⟩ := g
    exact no_norm_q k q h1 hI x y ((nrmL_iff k e q (x, y)).1 hg).1)
  show sumPow _ j (nrmL k e q) = _
  rw [this]; rfl

end LibAHeckeJ

#print axioms LibAHeckeJ.pw_one
#print axioms LibAHeckeJ.aJ_one
#print axioms LibAHeckeJ.aJ_split
#print axioms LibAHeckeJ.aJ_inert

#print axioms LibAHeckeJ.sumPow_one
#print axioms LibAHeckeJ.add_comm'
#print axioms LibAHeckeJ.add_zero'
