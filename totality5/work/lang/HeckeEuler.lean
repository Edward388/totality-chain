/-
  lang/HeckeEuler — G3 (T43): the Euler product of the theta series of the Hecke character of ℚ(i), coefficientwise for all odd n.

    c_one       c_1 = 1
    mult2       c_{mn} = c_m c_n for coprime odd m, n ≥ 1                     (HeckeMult.hecke_mult with Bezout from lib/Gcd)
    euler       for odd, pairwise coprime n₁, …, n_r:  c_{n₁⋯n_r} = c_{n₁} ⋯ c_{n_r}
  Taking the nᵢ to be the prime powers of n, c_n = ∏ c_{p^e}, with c_{p^e} from HeckePrime (split p: Σ_{j+l=e} π^j π̄^l, the
  recursion c_{p^{e+2}} = 2a c_{p^{e+1}} − p c_{p^e}) and HeckeInert (inert q: (−q)^{e/2} or 0): the Euler product
  L(θ_ψ, s) = ∏_{p split} (1 − 2a_p p^{−s} + p^{1−2s})^{−1} ∏_{q inert} (1 + q^{1−2s})^{−1} over odd n.
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.HeckeInert

namespace HeckeEuler

open FTAChain DetChain LibInt GaussEuclid GaussInt GaussFactor GaussUnique HeckeMult YMChain FiniteRecChain LibGcd

theorem c_one : c 1 = (Cyclo4.cyc4 LibInt.intR).one := by
  have hI : ∀ z, I 1 z = delta (Cyclo4.cyc4 LibInt.intR) z (Cyclo4.cyc4 LibInt.intR).one := fun z => by
    by_cases hz : PD 1 z
    · rw [I_pos _ _ hz]
      have hu : IsUnit (toGI z) := norm_one _ hz.1
      have h1 := GaussCube.unit_primary (toGI z) gone hu GaussCube.prim_one (by rw [HeckeInert.gone_right]; exact hz.2)
      unfold delta; rw [ite_pos' _ _ (toGI_inj z (Cyclo4.cyc4 LibInt.intR).one h1)]
    · rw [I_neg _ _ hz]
      unfold delta; rw [ite_neg' _ _ (fun e => hz (by rw [e]; exact ⟨rfl, GaussCube.prim_one⟩))]
  unfold c
  rw [sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun z => by rw [hI z])]
  exact pick_box (Cyclo4.cyc4 LibInt.intR) (fun z => z) (Cyclo4.cyc4 LibInt.intR).one 1 (Nat.le_refl 1) (Nat.zero_le 1)

def Cop (m n : Nat) : Prop := ∀ d, d ∣ m → d ∣ n → d = 1
def Odd' (n : Nat) : Prop := ∃ k, Int.ofNat n = 2 * k + 1

/-- **c_{mn} = c_m c_n** for coprime odd m, n. -/
theorem mult2 (m n : Nat) (hmo : Odd' m) (hno : Odd' n) (hc : Cop m n) : c (m * n) = (Cyclo4.cyc4 LibInt.intR).mul (c m) (c n) := by
  match m, n, hmo, hno with
  | 0, _, ⟨k, hk⟩, _ => exact absurd (show (0 : Int) = 2 * k + 1 from hk) (fun e => GaussInt.int_odd_ne_even k 0 (e.symm.trans rfl))
  | _, 0, _, ⟨k, hk⟩ => exact absurd (show (0 : Int) = 2 * k + 1 from hk) (fun e => GaussInt.int_odd_ne_even k 0 (e.symm.trans rfl))
  | m' + 1, n' + 1, ⟨km, hm⟩, ⟨kn, hn⟩ =>
    match coprime_bezout hc with
    | ⟨s, t, hst⟩ => exact hecke_mult m' n' s t km kn hst hm hn

def prodN : List Nat → Nat
  | [] => 1
  | n :: ns => n * prodN ns

def prodE : List (Int × Int) → Int × Int
  | [] => (Cyclo4.cyc4 LibInt.intR).one
  | z :: zs => (Cyclo4.cyc4 LibInt.intR).mul z (prodE zs)

def Good : List Nat → Prop
  | [] => True
  | n :: ns => Odd' n ∧ Cop n (prodN ns) ∧ Good ns

theorem odd_mul (m n : Nat) (hm : Odd' m) (hn : Odd' n) : Odd' (m * n) :=
  match hm, hn with
  | ⟨a, ha⟩, ⟨b, hb⟩ => ⟨2 * a * b + a + b, by
      show Int.ofNat m * Int.ofNat n = _; rw [ha, hb]; lib_int⟩

theorem good_odd : ∀ ns : List Nat, Good ns → Odd' (prodN ns)
  | [], _ => ⟨0, rfl⟩
  | _ :: ns, ⟨hn, _, hg⟩ => odd_mul _ _ hn (good_odd ns hg)

/-- **The Euler product, coefficientwise**: c_{n₁⋯n_r} = c_{n₁}⋯c_{n_r} for odd pairwise coprime nᵢ. -/
theorem euler : ∀ ns : List Nat, Good ns → c (prodN ns) = prodE (ns.map c)
  | [], _ => c_one
  | n :: ns, ⟨hn, hc, hg⟩ => by
    show c (n * prodN ns) = (Cyclo4.cyc4 LibInt.intR).mul (c n) (prodE (ns.map c))
    rw [mult2 n _ hn (good_odd ns hg) hc, euler ns hg]

end HeckeEuler

#print axioms HeckeEuler.c_one
#print axioms HeckeEuler.mult2
#print axioms HeckeEuler.odd_mul
#print axioms HeckeEuler.good_odd
#print axioms HeckeEuler.euler
