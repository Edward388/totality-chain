/-
  lib/acc/AccMixAff.lean — T46 shared library, P vs NP cell 5' (round 807). **Mixed-weight coefficients are affine
  along zero-mod-3 blocks.** For f of period 6 in W (Wp), residues nb, ob, nc, oc < 6 with ob + 2 nb = oc + 2 nc = 0
  mod 3 and v < 6: D1^(nb+nc) f (v + ob + oc) = D1^nb f (v + ob) xor D1^nc f (v + oc) xor f v (aff_f). Proved from the
  table AccMixAffTab.aff_all through AccMixBridge (masks), with the zero function handled separately. Lean 4 core
  only, proofs by hand, no axioms.
-/
import lib.acc.AccMixAffTab
namespace LibAccMixAff
set_option autoImplicit false
open LibMod (md md_lt)
open LibAccMixDiff (Dpow Per6 Dpow_per)
open LibAccMixW (Wp)
open LibAccMixWin (anyB allB bit Dk Wtab memL allL)
open LibAccMixBridge (msk bit_msk Dk_msk msk_W allB_get)
open LibAccMixWinP (anyB_get allL_get)
open LibAccMixRes (per_md)
open LibAccMixWindow (mod6 pow_false anyB_false)
open LibAccMixAffTab (z3 affOK aff_all)

theorem rd (f : Nat → Bool) (hf : Per6 f) (k x : Nat) : Dpow 1 k f (x % 6) = Dpow 1 k f x := by
  rw [mod6]; exact (per_md _ (Dpow_per 1 k f hf) x).symm

theorem bk (f : Nat → Bool) (hf : Per6 f) (k o : Nat) (ho : o < 6) : bit (Dk (msk f) k) o = Dpow 1 k f o := by
  rw [Dk_msk f hf k, bit_msk _ o ho]

theorem mod_lt6 (x : Nat) : x % 6 < 6 := by rw [mod6]; exact md_lt (Nat.succ_pos 5) x

theorem beq_eq (a b : Bool) (h : Bool.beq a b = true) : a = b := by
  revert h; cases a <;> cases b <;> intro h <;> first | rfl | exact absurd h (by decide)

theorem or_r (b : Bool) (h : (!(true && true) || b) = true) : b = true := h

/-- **Affine along zero-mod-3 blocks (one gate).** -/
theorem aff_f (f : Nat → Bool) (hf : Per6 f) (hw : Wp f) (nb ob nc oc : Nat) (h1 : nb < 6) (h2 : ob < 6)
    (h3 : nc < 6) (h4 : oc < 6) (z : z3 nb ob = true) (z' : z3 nc oc = true) (v : Nat) (hv : v < 6) :
    Dpow 1 (nb + nc) f (v + ob + oc) = xor (xor (Dpow 1 nb f (v + ob)) (Dpow 1 nc f (v + oc))) (f v) := by
  cases ha : anyB 6 f with
  | false =>
    have z0 : ∀ u, f u = false := fun u => by
      rw [per_md f hf u]; exact anyB_false f 6 ha _ (md_lt (Nat.succ_pos 5) u)
    rw [pow_false f z0, pow_false f z0, pow_false f z0, z0]; rfl
  | true =>
    obtain ⟨i, hi, hti⟩ := anyB_get f 6 ha
    have hm := msk_W f hw hf ⟨i, hi, hti⟩
    have a := allL_get affOK Wtab (msk f) aff_all hm
    have a1 := allB_get _ 6 a nb h1
    have a2 := allB_get _ 6 a1 ob h2
    have a3 := allB_get _ 6 a2 nc h3
    have a4 := allB_get _ 6 a3 oc h4
    have a5 : (!(z3 nb ob && z3 nc oc) || allB 6 fun v =>
      Bool.beq (bit (Dk (msk f) (nb + nc)) ((v + ob + oc) % 6))
        (xor (xor (bit (Dk (msk f) nb) ((v + ob) % 6)) (bit (Dk (msk f) nc) ((v + oc) % 6))) (bit (msk f) v))) = true := a4
    rw [z, z'] at a5
    have a6 := allB_get _ 6 (or_r _ a5) v hv
    have a7 := beq_eq _ _ a6
    rw [bk f hf _ _ (mod_lt6 _), bk f hf _ _ (mod_lt6 _), bk f hf _ _ (mod_lt6 _), bit_msk f v hv,
      rd f hf, rd f hf, rd f hf] at a7
    exact a7

end LibAccMixAff

#print axioms LibAccMixAff.rd
#print axioms LibAccMixAff.bk
#print axioms LibAccMixAff.mod_lt6
#print axioms LibAccMixAff.beq_eq
#print axioms LibAccMixAff.or_r
#print axioms LibAccMixAff.aff_f
