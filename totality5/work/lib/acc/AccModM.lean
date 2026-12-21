/-
  lib/acc/AccModM.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, step B1): a MOD m gate for composite m
  is the OR of MOD q gates over a list of pairwise coprime factors q of m, and for prime-power factors each MOD p^e is
  again an OR of MOD p gates on elementary symmetric functions of the gate outputs (Beigel–Tarui's MOD m → MOD p step).
    prodL qs          product of a list of moduli
    PCopL qs          the moduli are pairwise coprime
    anyM c qs         OR over q in qs of the MOD q gate on the count c
    modB_prodL        0 < q for all q, pairwise coprime  ⇒  modB (prodL qs) c = anyM c qs
    anyPE ks l        OR over (k, e) in ks of anyE (k + 1) e l   (MOD (k+1)^e via e_((k+1)^j), j < e)
    modB_prodPE       primes k + 1, prime powers positive and pairwise coprime  ⇒
                      modB (prodL (qsOf ks)) (cntB l) = anyPE ks l
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CRTList
import lib.acc.AccCRT
import lib.acc.AccModPe

namespace LibAccModM
open LibMod LibBinom LibZp LibAccLucasB LibAccLucasC LibAccFermatInd LibAccEsymB LibAccModPe LibCRTList LibAccCRT

/-- Product of a list of moduli. -/
def prodL : List Nat → Nat
  | [] => 1
  | q :: qs => q * prodL qs

/-- Every member satisfies P (own recursion, no list-membership lemmas). -/
def AllL (P : Nat → Prop) : List Nat → Prop
  | [] => True
  | q :: qs => P q ∧ AllL P qs

/-- The moduli are pairwise coprime. -/
def PCopL : List Nat → Prop
  | [] => True
  | q :: qs => AllL (cop q) qs ∧ PCopL qs

/-- OR over the list of the MOD q gates on the count c. -/
def anyM (c : Nat) : List Nat → Bool
  | [] => false
  | q :: qs => (modB q c || anyM c qs)

theorem prodL_pos : ∀ qs : List Nat, AllL (fun q => 0 < q) qs → 0 < prodL qs
  | [], _ => Nat.zero_lt_one
  | _ :: qs, ⟨h1, h2⟩ => Nat.mul_pos h1 (prodL_pos qs h2)

theorem cop_prodL (m : Nat) : ∀ qs : List Nat, AllL (cop m) qs → cop m (prodL qs)
  | [], _ => cop_one m
  | _ :: qs, ⟨h1, h2⟩ => cop_mul h1 (cop_prodL m qs h2)

/-- The MOD 1 gate is always false. -/
theorem modB_one (c : Nat) : modB 1 c = false :=
  modB_false (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (md_lt Nat.zero_lt_one c)))

/-- **MOD (q_1 ⋯ q_r) = OR of the MOD q_i, for pairwise coprime positive q_i.** -/
theorem modB_prodL : ∀ qs : List Nat, AllL (fun q => 0 < q) qs → PCopL qs → ∀ c, modB (prodL qs) c = anyM c qs
  | [], _, _, c => modB_one c
  | q :: qs, ⟨hq, hqs⟩, ⟨hc, hcs⟩, c => by
    show modB (q * prodL qs) c = (modB q c || anyM c qs)
    rw [modB_cop hq (prodL_pos qs hqs) (cop_prodL q qs hc) c, modB_prodL qs hqs hcs c]

/-- Prime powers (k + 1)^e of a list of pairs (k, e). -/
def qsOf : List (Nat × Nat) → List Nat
  | [] => []
  | ke :: ks => pp (ke.1 + 1) ke.2 :: qsOf ks

/-- Every pair has k + 1 prime. -/
def AllPrime : List (Nat × Nat) → Prop
  | [] => True
  | ke :: ks => Prime1 ke.1 ∧ AllPrime ks

/-- OR over the pairs (k, e) of MOD (k+1)^e written as OR over j < e of MOD (k+1) on e_((k+1)^j)(l). -/
def anyPE : List (Nat × Nat) → List Bool → Bool
  | [], _ => false
  | ke :: ks, l => (anyE (ke.1 + 1) ke.2 l || anyPE ks l)

theorem anyM_qsOf (l : List Bool) : ∀ ks : List (Nat × Nat), AllPrime ks → anyM (cntB l) (qsOf ks) = anyPE ks l
  | [], _ => rfl
  | ke :: ks, ⟨hp, hks⟩ => by
    show (modB (pp (ke.1 + 1) ke.2) (cntB l) || anyM (cntB l) (qsOf ks)) = (anyE (ke.1 + 1) ke.2 l || anyPE ks l)
    rw [modB_pp_esym hp ke.2 l, anyM_qsOf l ks hks]

/-- **A MOD m gate with m = Π (k_i + 1)^(e_i) (distinct primes) on the gate outputs l is the OR over i and j < e_i of
    the MOD (k_i + 1) gates on e_((k_i+1)^j)(l).** -/
theorem modB_prodPE (ks : List (Nat × Nat)) (hp : AllPrime ks) (hpos : AllL (fun q => 0 < q) (qsOf ks))
    (hc : PCopL (qsOf ks)) (l : List Bool) : modB (prodL (qsOf ks)) (cntB l) = anyPE ks l := by
  rw [modB_prodL (qsOf ks) hpos hc (cntB l), anyM_qsOf l ks hp]

end LibAccModM

#print axioms LibAccModM.prodL_pos
#print axioms LibAccModM.cop_prodL
#print axioms LibAccModM.modB_one
#print axioms LibAccModM.modB_prodL
#print axioms LibAccModM.anyM_qsOf
#print axioms LibAccModM.modB_prodPE
