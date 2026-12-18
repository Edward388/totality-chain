/-
  ym/TMCoverPAB — T45, G6: TMCoverPA.cover_mid with an explicit step bound: for every t ∈ [1/2, 2/1] and every truncation
  within the tail, the flow is in Cone(1/16) after at most 16 Migdal steps (lenOK on the model list). No axioms.
-/
import ym.TMCoverPA
import ym.TMCoverTB

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace TMCoverPAB

open YMChain SU2Char TMCover TMCoverT TMCoverTB MigdalCone LinkIntegral

theorem len_ok : lenOK 16 TMCoverPA.allMs = true := by decide +kernel

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

theorem cover_midB (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (t : R) (ht1 : O.le (cN K 1018517988167243043134222844204689080525734196832968125318070224677190649881668353091698688) (K.mul (cN K 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376) t)) (ht2 : O.le (K.mul (cN K 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376) t) (cN K 4074071952668972172536891376818756322102936787331872501272280898708762599526673412366794752))
    (ε : R) (hε : K.mul (cN K 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376) ε = cN K 105312291668557186697918027683670432318895095400549111254310977536) (Kk2 : Nat)
    (hlo : ∀ n, O.le (SU2CharExp.cS K O F t n (29 + 1)) (SU2CharExp.cS K O F t n (Kk2 + 1)))
    (hup : ∀ n, O.le (SU2CharExp.cS K O F t n (Kk2 + 1)) (K.add (SU2CharExp.cS K O F t n (29 + 1)) ε)) :
    ∃ k, k ≤ 16 ∧ ∀ j, ConeBound.Bd K O (pwR K h 4) 0 (K.one :: mkIt K O F 10 (WilsonCone.wl K O F t Kk2 11).tail (k + j)) := by
  obtain ⟨m, ms, e, e1, e2⟩ := TMCoverPA.first_eq
  have hc : allCP 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376 12 10 29 105312291668557186697918027683670432318895095400549111254310977536 (m :: ms) = true := by rw [← e]; exact TMCoverPA.all_ok
  have hg : contig (m :: ms) = true := by rw [← e]; exact TMCoverPA.all_contig
  have hl : lenOK 16 (m :: ms) = true := by rw [← e]; exact len_ok
  apply cover_listTB K O F h1 h10 h hh h0 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376 12 10 29 105312291668557186697918027683670432318895095400549111254310977536 16 (by decide) t ε hε Kk2 hlo hup ms m hc hg hl
  · rw [e1, cN_add]
    have := O.add_le_add _ _ _ _ ht1 (O.le_refl (cN K m.2.1))
    exact this
  · rw [e2]; exact ht2

end TMCoverPAB

#print axioms TMCoverPAB.cover_midB
