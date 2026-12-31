/-
  lib/acc/AccCertPos.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, S1 of window 5, answer of
  2026-12-19): the width bound of toLC from the certificate itself. CertP ps fac m adds to CertOK the condition
  AllPosE (fac m): every pair (k, e) has e ≥ 1 and k ≥ 1 (k ≥ 1 is needed because Prime1 0 holds, so pairs (0, e)
  could repeat). Then the primes of a certificate are distinct (coprime powers of the same prime would share k + 1),
  and a distinct list inside ps has at most |ps| entries (pigeonhole), so each MOD gate has at most |ps| ≤ R pieces.
    eraseN, len_erase, mem_erase, DistL, pigeon     pigeonhole for lists of naturals
    AllPosE, dist_fac, nPieces_le                   a certificate has at most |ps| pairs
    CertP, mods_mono, layer_width_cert, layer_value_cert
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccToLCShape

namespace LibAccCertPos
open Found.Pnp815 LibMod LibAccModM LibAccLucasB LibAccLayerC LibAccTimedSlots LibAccPrimeList LibAccToLC
  LibAccToLCShape LibCRTList

theorem or_false {a b : Bool} (h : (a || b) = false) : a = false ∧ b = false := by
  cases a <;> cases b
  · exact ⟨rfl, rfl⟩
  · exact Bool.noConfusion h
  · exact Bool.noConfusion h
  · exact Bool.noConfusion h

theorem beq_eq {a b : Nat} (h : Nat.beq a b = true) : a = b := Nat.eq_of_beq_eq_true h

theorem beq_symm_false {a b : Nat} (h : Nat.beq a b = false) : Nat.beq b a = false := by
  cases h' : Nat.beq b a with
  | false => rfl
  | true => rw [beq_eq h', beq_self] at h; exact Bool.noConfusion h

/-- remove the first a. -/
def eraseN (a : Nat) : List Nat → List Nat
  | [] => []
  | b :: l => match Nat.beq a b with
    | true => l
    | false => b :: eraseN a l

theorem len_erase (a : Nat) : ∀ l : List Nat, memB a l = true → (eraseN a l).length + 1 = l.length
  | [], h => Bool.noConfusion h
  | b :: l, h => by
    cases hb : Nat.beq a b with
    | true => show (match Nat.beq a b with | true => l | false => b :: eraseN a l).length + 1 = l.length + 1; rw [hb]
    | false =>
      have h' : memB a l = true := by
        have e : (Nat.beq a b || memB a l) = true := h
        rw [hb] at e; exact e
      show (match Nat.beq a b with | true => l | false => b :: eraseN a l).length + 1 = l.length + 1
      rw [hb]
      show (eraseN a l).length + 1 + 1 = l.length + 1
      rw [len_erase a l h']

theorem mem_erase (a x : Nat) (hx : Nat.beq x a = false) : ∀ l : List Nat, memB x l = true → memB x (eraseN a l) = true
  | [], h => Bool.noConfusion h
  | b :: l, h => by
    cases hb : Nat.beq a b with
    | true =>
      show memB x (match Nat.beq a b with | true => l | false => b :: eraseN a l) = true
      rw [hb]
      have e : (Nat.beq x b || memB x l) = true := h
      rw [← beq_eq hb, hx] at e; exact e
    | false =>
      show memB x (match Nat.beq a b with | true => l | false => b :: eraseN a l) = true
      rw [hb]
      show (Nat.beq x b || memB x (eraseN a l)) = true
      cases hxb : Nat.beq x b with
      | true => rfl
      | false =>
        have e : (Nat.beq x b || memB x l) = true := h
        rw [hxb] at e
        exact mem_erase a x hx l e

/-- the entries are pairwise distinct. -/
def DistL : List Nat → Prop
  | [] => True
  | a :: l => memB a l = false ∧ DistL l

theorem subB_erase (S : List Nat) (a : Nat) : ∀ l : List Nat, memB a l = false → SubB S l → SubB (eraseN a S) l
  | [], _, _ => trivial
  | x :: l, ha, ⟨h1, h2⟩ =>
    match or_false ha with
    | ⟨hax, hal⟩ => ⟨mem_erase a x (beq_symm_false hax) S h1, subB_erase S a l hal h2⟩

/-- **Pigeonhole:** a distinct list inside S has at most |S| entries. -/
theorem pigeon : ∀ (l S : List Nat), DistL l → SubB S l → l.length ≤ S.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l, S, ⟨hd1, hd2⟩, ⟨hs1, hs2⟩ => by
    have h := pigeon l (eraseN a S) hd2 (subB_erase S a l hd1 hs2)
    rw [← len_erase a S hs1]
    exact Nat.succ_le_succ h

/-- every pair (k, e) has k ≥ 1 and e ≥ 1. -/
def AllPosE : List (Nat × Nat) → Prop
  | [] => True
  | ke :: ks => 1 ≤ ke.1 ∧ 1 ≤ ke.2 ∧ AllPosE ks

theorem dvd_pp (p : Nat) : ∀ e, 1 ≤ e → p ∣ pp p e
  | 0, h => absurd h (Nat.not_succ_le_zero 0)
  | e + 1, _ => ⟨pp p e, rfl⟩

theorem notmem (k e : Nat) (hk : 1 ≤ k) (he : 1 ≤ e) :
    ∀ ks : List (Nat × Nat), AllPosE ks → AllL (cop (pp (k + 1) e)) (qsOf ks) → memB k (facPs ks) = false
  | [], _, _ => rfl
  | ke :: ks, ⟨_, he', hp⟩, ⟨hc, hcs⟩ => by
    show (Nat.beq k ke.1 || memB k (facPs ks)) = false
    cases hb : Nat.beq k ke.1 with
    | true =>
      have hkk : k = ke.1 := beq_eq hb
      have d1 : k + 1 ∣ pp (k + 1) e := dvd_pp (k + 1) e he
      have d2 : k + 1 ∣ pp (ke.1 + 1) ke.2 := by rw [← hkk]; exact dvd_pp (k + 1) ke.2 he'
      have h1 : k + 1 = 1 := hc (k + 1) d1 d2
      have h0 : k = 0 := Nat.succ.inj h1
      rw [h0] at hk
      exact absurd hk (Nat.not_succ_le_zero 0)
    | false => exact notmem k e hk he ks hp hcs

/-- **The primes of a certificate are distinct.** -/
theorem dist_fac : ∀ ks : List (Nat × Nat), AllPosE ks → PCopL (qsOf ks) → DistL (facPs ks)
  | [], _, _ => trivial
  | ke :: ks, ⟨hk, he, hp⟩, ⟨hc, hcs⟩ => ⟨notmem ke.1 ke.2 hk he ks hp hc, dist_fac ks hp hcs⟩

theorem len_facPs : ∀ ks : List (Nat × Nat), (facPs ks).length = nPieces ks
  | [] => rfl
  | _ :: ks => by show (facPs ks).length + 1 = nPieces ks + 1; rw [len_facPs ks]

/-- **A certificate has at most |ps| pairs.** -/
theorem nPieces_le (ps : List Nat) (ks : List (Nat × Nat)) (hpos : AllPosE ks) (hcop : PCopL (qsOf ks))
    (hsub : SubB ps (facPs ks)) : nPieces ks ≤ ps.length := by
  rw [← len_facPs ks]; exact pigeon _ ps (dist_fac ks hpos hcop) hsub

/-- the certificate of window 5's answer: CertOK and every pair with k ≥ 1, e ≥ 1. -/
def CertP (ps : List Nat) (fac : Nat → List (Nat × Nat)) (m : Nat) : Prop :=
  CertOK ps fac m ∧ AllPosE (fac m)

section
variable (P Q : Nat → Prop) (hPQ : ∀ m, P m → Q m)
include hPQ

set_option linter.unusedSectionVars false in
mutual
theorem mods_mono : ∀ f : AF, ModsOK P f → ModsOK Q f
  | .var _, _ => trivial
  | .neg f, h => mods_mono f h
  | .andG l, h => mods_monoL l h
  | .orG l, h => mods_monoL l h
  | .modG m l, h => ⟨hPQ m h.1, mods_monoL l h.2⟩
theorem mods_monoL : ∀ l : AFL, ModsOKL P l → ModsOKL Q l
  | .nil, _ => trivial
  | .cons f l, h => ⟨mods_mono f h.1, mods_monoL l h.2⟩
end

end

theorem certP_pieces (ps : List Nat) (fac : Nat → List (Nat × Nat)) (R : Nat) (hR : ps.length ≤ R) (m : Nat)
    (h : CertP ps fac m) : nPieces (fac m) ≤ R :=
  Nat.le_trans (nPieces_le ps (fac m) h.2 h.1.2.2.1 h.1.1) hR

/-- **Width from the certificate:** each layer of toLC has at most n + (R+1)·szA f gates. -/
theorem layer_width_cert (n R : Nat) (ps : List Nat) (fac : Nat → List (Nat × Nat)) (f : AF)
    (hR : ps.length ≤ R) (hc : ModsOK (CertP ps fac) f) (l : Nat) :
    (layerOf (toSlots n R ps fac f) l).length ≤ n + (R + 1) * szA f :=
  layer_width_le n R ps fac f (mods_mono _ _ (certP_pieces ps fac R hR) f hc) l

/-- **Value under the certificate CertP.** -/
theorem layer_value_cert (n R : Nat) (ps : List Nat) (fac : Nat → List (Nat × Nat)) (f : AF) (x : Nat → Bool)
    (hR : ps.length ≤ R) (hv : VarsOK n f) (hc : ModsOK (CertP ps fac) f) :
    evLC n (toLC n R ps fac f) x = evA x f :=
  layer_value n R ps fac f x hR hv (mods_mono _ _ (fun _ h => h.1) f hc)

end LibAccCertPos

#print axioms LibAccCertPos.or_false
#print axioms LibAccCertPos.beq_symm_false
#print axioms LibAccCertPos.len_erase
#print axioms LibAccCertPos.mem_erase
#print axioms LibAccCertPos.subB_erase
#print axioms LibAccCertPos.pigeon
#print axioms LibAccCertPos.notmem
#print axioms LibAccCertPos.dist_fac
#print axioms LibAccCertPos.nPieces_le
#print axioms LibAccCertPos.mods_mono
#print axioms LibAccCertPos.layer_width_cert
#print axioms LibAccCertPos.layer_value_cert

#print axioms LibAccCertPos.beq_eq
#print axioms LibAccCertPos.dvd_pp
#print axioms LibAccCertPos.len_facPs
#print axioms LibAccCertPos.mods_monoL
#print axioms LibAccCertPos.certP_pieces
