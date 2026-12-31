/-
  lib/SigmaModP.lean — T46 shared library, cycle 824 (G789): σ(pn) ≡ σ(n) (mod p) — in a commutative ring of characteristic p.

    sum_filt_eq     if q a = false ⇒ g a = 0, then Σ_l g = Σ_{filt q l} g
    castN_pmul      castN p = 0 ⇒ (p ∣ d ⇒ castN d = 0)
    sigma_p         p prime, castN p = 0, n > 0:  Σ_{d ∣ pn} castN d = Σ_{d ∣ n} castN d
  (Divisors divisible by p contribute 0; divisors not divisible by p are the same for pn and n — Gauss's lemma.)
  Lean 4 core only, no axioms.
-/
import lib.TPLambert2
import lib.DivisorsDist

namespace LibSigmaModP
open DetChain LibRing LibSum LibDivs

variable {R : Type} (K : CRing R)

theorem sum_filt_eq (q : Nat → Bool) (g : Nat → R) (hg : ∀ a, q a = false → g a = K.zero) :
    ∀ l : List Nat, sum (toSemi K) g l = sum (toSemi K) g (LibDist.filt q l)
  | [] => rfl
  | a :: l => by
    show K.add (g a) (sum (toSemi K) g l) = sum (toSemi K) g (cond (q a) (a :: LibDist.filt q l) (LibDist.filt q l))
    cases h : q a with
    | true => show _ = K.add (g a) _; rw [sum_filt_eq q g hg l]
    | false => show _ = sum (toSemi K) g (LibDist.filt q l); rw [hg a h, sum_filt_eq q g hg l]; exact K.zero_add _

def pd (p d : Nat) : Bool := Nat.beq (LibMod.md p d) 0

theorem castN_pdiv {p : Nat} (hc : castN K p = K.zero) (d : Nat) (h : pd p d = true) : castN K d = K.zero := by
  have hm : LibMod.md p d = 0 := Nat.eq_of_beq_eq_true h
  rw [LibMod.spec p d, hm, Nat.add_zero, LibRingZ.castN_mul', hc]; lib_ring

/-- **σ(pn) ≡ σ(n) (mod p).** -/
theorem sigma_p {p : Nat} (hp : LibPrimePow.Prime p) (hc : castN K p = K.zero) {n : Nat} (hn : 0 < n) :
    sum (toSemi K) (castN K) (divs (p * n)) = sum (toSemi K) (castN K) (divs n) := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp.1
  let q : Nat → Bool := fun d => !(pd p d)
  have hg : ∀ a, q a = false → castN K a = K.zero := fun a h => by
    have : pd p a = true := by
      cases e : pd p a with
      | true => rfl
      | false =>
        have h' : (!(pd p a)) = false := h
        rw [e] at h'; exact absurd h' (by decide)
    exact castN_pdiv K hc a this
  rw [sum_filt_eq K q _ hg, sum_filt_eq K q _ hg (divs n)]
  have hpn : 0 < p * n := Nat.mul_pos hp0 hn
  have nd : ∀ d, q d = true → ¬ p ∣ d := fun d hq hpd => by
    have : pd p d = true := by show Nat.beq (LibMod.md p d) 0 = true; rw [LibMod.md_zero_of_dvd hp0 hpd]; rfl
    have hq' : (!(pd p d)) = true := hq
    rw [this] at hq'; exact absurd hq' (by decide)
  apply LibCharOrth.sum_dist_eq K _ _ _ (LibDist.dist_filt _ (LibDivsDist.divs_dist _)) (LibDist.dist_filt _ (LibDivsDist.divs_dist _))
  · intro d hd
    have ⟨hm, hq⟩ := LibDist.mem_filt hd
    have ⟨h1, hdv⟩ := mem_divs hm
    refine LibDist.filt_mem (divs_of hn h1 ?_) hq
    refine LibGcd.gauss (n := p) (fun e he1 he2 => ?_) (by rw [Nat.mul_comm]; exact hdv)
    rcases hp.2 e he2 with h | h
    · exact h
    · exact absurd (h ▸ he1) (nd d hq)
  · intro d hd
    have ⟨hm, hq⟩ := LibDist.mem_filt hd
    have ⟨h1, hdv⟩ := mem_divs hm
    exact LibDist.filt_mem (divs_of hpn h1 (LibCRTList.dvd_trans' hdv (Nat.dvd_mul_left n p))) hq

end LibSigmaModP

#print axioms LibSigmaModP.sigma_p

#print axioms LibSigmaModP.sum_filt_eq
#print axioms LibSigmaModP.castN_pdiv
