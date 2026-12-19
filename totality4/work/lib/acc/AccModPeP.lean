/-
  lib/acc/AccModPeP.lean — T46 shared library, ACC0 groundwork (P vs NP step 3, Beigel–Tarui): a MOD p^e gate over
  AND gates as one bit-mask polynomial whose value at every input is the gate's 0/1 value modulo p^(2^j).
  By Lucas (lib/acc/AccLucasC) MOD p^e (c) = OR over i < e of MOD p (C(c, p^i)); each MOD p (C(c, p^i)) is the amplified
  polynomial of e_(p^i) of the AND gates (lib/acc/AccEsymM, lib/acc/AccAmpMod), and OR is a + b − a·b.
    gateE n ms k j q   ampMN j ((e_q of ms)^k)
    gateE_spec         ∃ t, value = [p ∤ C(cnt, q)] + t · p^(2^j)
    orM n P Q          P + Q − P·Q
    or_res             a = α + s M, b = β + t M (α, β ∈ {0,1})  ⇒  a + b − a b = (α OR β) + u M
    modPeP n ms k e j  OR over i < e of gateE n ms k j (p^i)
    modPeP_spec        ∃ T, value = [p^e ∤ cnt] + T · p^(2^j)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccEsymM
import lib.acc.AccModPe

namespace LibAccModPeP
open LibMod LibInt LibBinom LibZp LibAccMultilin LibAccModAmp LibAccFermatInd LibAccLucasB LibAccLucasC LibAccPolyAmp
  LibAccAmpMod LibAccGatePoly LibAccEsymM

def gateE (n : Nat) (ms : List Nat) (k j q : Nat) : PolM := ampMN n j (powM n (esymM n ms q) k)

theorem gateE_spec {k : Nat} (hk : 1 ≤ k) (hq : Prime1 k) (n : Nat) (ms : List Nat) (j q x : Nat) :
    ∃ t : Int, evalM n x (gateE n ms k j q) = Int.ofNat (bI (modB (k + 1) (C (cntN n x ms) q))) + t * sqN (Int.ofNat (k + 1)) j := by
  unfold gateE
  rw [evalM_ampMN, evalM_powM, evalM_esymM, ← ofNat_pow]
  exact amp_mod_gate hk hq _ j

/-- P + Q − P·Q. -/
def orM (n : Nat) (P Q : PolM) : PolM := P ++ Q ++ scM (-1) (mulM n P Q)

theorem evalM_orM (n x : Nat) (P Q : PolM) :
    evalM n x (orM n P Q) = evalM n x P + evalM n x Q - evalM n x P * evalM n x Q := by
  unfold orM; rw [evalM_app, evalM_app, evalM_scM, evalM_mulM]
  generalize evalM n x P = a; generalize evalM n x Q = b; lib_int

theorem or_res (M : Int) (α β : Bool) (s t : Int) : ∃ u : Int,
    (Int.ofNat (bI α) + s * M) + (Int.ofNat (bI β) + t * M) - (Int.ofNat (bI α) + s * M) * (Int.ofNat (bI β) + t * M)
      = Int.ofNat (bI (α || β)) + u * M := by
  cases α <;> cases β
  · exact ⟨s + t - s * t * M, by show (0 + s * M) + (0 + t * M) - (0 + s * M) * (0 + t * M) = 0 + _ * M; lib_int⟩
  · exact ⟨s + t - s - s * t * M, by show (0 + s * M) + (1 + t * M) - (0 + s * M) * (1 + t * M) = 1 + _ * M; lib_int⟩
  · exact ⟨s + t - t - s * t * M, by show (1 + s * M) + (0 + t * M) - (1 + s * M) * (0 + t * M) = 1 + _ * M; lib_int⟩
  · exact ⟨s + t - t - s - s * t * M, by show (1 + s * M) + (1 + t * M) - (1 + s * M) * (1 + t * M) = 1 + _ * M; lib_int⟩

/-- OR over i < e of the gate polynomials for C(cnt, p^i). -/
def modPeP (n : Nat) (ms : List Nat) (k j : Nat) : Nat → PolM
  | 0 => []
  | e + 1 => orM n (modPeP n ms k j e) (gateE n ms k j (pp (k + 1) e))

theorem modPeP_any {k : Nat} (hk : 1 ≤ k) (hq : Prime1 k) (n : Nat) (ms : List Nat) (j x : Nat) : ∀ e,
    ∃ T : Int, evalM n x (modPeP n ms k j e) = Int.ofNat (bI (anyC (k + 1) e (cntN n x ms))) + T * sqN (Int.ofNat (k + 1)) j
  | 0 => ⟨0, by show (0 : Int) = 0 + 0 * _; lib_int⟩
  | e + 1 =>
    match modPeP_any hk hq n ms j x e, gateE_spec hk hq n ms j (pp (k + 1) e) x with
    | ⟨s, hs⟩, ⟨t, ht⟩ =>
      match or_res (sqN (Int.ofNat (k + 1)) j) (anyC (k + 1) e (cntN n x ms))
          (modB (k + 1) (C (cntN n x ms) (pp (k + 1) e))) s t with
      | ⟨u, hu⟩ => ⟨u, by
          show evalM n x (orM n (modPeP n ms k j e) (gateE n ms k j (pp (k + 1) e))) = _
          rw [evalM_orM, hs, ht, hu]; rfl⟩

/-- **The MOD p^e gate polynomial: value = [p^e ∤ cnt] modulo p^(2^j).** -/
theorem modPeP_spec {k : Nat} (hk : 1 ≤ k) (hq : Prime1 k) (n : Nat) (ms : List Nat) (j x e : Nat) :
    ∃ T : Int, evalM n x (modPeP n ms k j e) = Int.ofNat (bI (modB (pp (k + 1) e) (cntN n x ms))) + T * sqN (Int.ofNat (k + 1)) j := by
  rw [modB_pp_any hq]; exact modPeP_any hk hq n ms j x e

end LibAccModPeP


#print axioms LibAccModPeP.gateE
#print axioms LibAccModPeP.gateE_spec
#print axioms LibAccModPeP.orM
#print axioms LibAccModPeP.evalM_orM
#print axioms LibAccModPeP.or_res
#print axioms LibAccModPeP.modPeP
#print axioms LibAccModPeP.modPeP_any
#print axioms LibAccModPeP.modPeP_spec
