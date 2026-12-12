/-
  ym/TMCoverAll — T45, B1q middle range: every β ∈ [1, 4] (t = β/2 ∈ [1/2, 2]).
  118 batches of Taylor-model certificates (cert/cover_gen.py, emitted by cert/emit_all.py, kernel-checked on Kamiak),
  contiguous over S t ∈ [S/2, 2S], S = 2^300. Together with CertCover2.cover01 (β ∈ [0, 1]) the 4D Migdal flow from the Wilson
  weight enters Cone(1/16) for every β ∈ [0, 4].
  Lean 4 core only, no axioms.
-/
import ym.TMB0
import ym.TMB1
import ym.TMB2
import ym.TMB3
import ym.TMB4
import ym.TMB5
import ym.TMB6
import ym.TMB7
import ym.TMB8
import ym.TMB9
import ym.TMB10
import ym.TMB11
import ym.TMB12
import ym.TMB13
import ym.TMB14
import ym.TMB15
import ym.TMB16
import ym.TMB17
import ym.TMB18
import ym.TMB19
import ym.TMB20
import ym.TMB21
import ym.TMB22
import ym.TMB23
import ym.TMB24
import ym.TMB25
import ym.TMB26
import ym.TMB27
import ym.TMB28
import ym.TMB29
import ym.TMB30
import ym.TMB31
import ym.TMB32
import ym.TMB33
import ym.TMB34
import ym.TMB35
import ym.TMB36
import ym.TMB37
import ym.TMB38
import ym.TMB39
import ym.TMB40
import ym.TMB41
import ym.TMB42
import ym.TMB43
import ym.TMB44
import ym.TMB45
import ym.TMB46
import ym.TMB47
import ym.TMB48
import ym.TMB49
import ym.TMB50
import ym.TMB51
import ym.TMB52
import ym.TMB53
import ym.TMB54
import ym.TMB55
import ym.TMB56
import ym.TMB57
import ym.TMB58
import ym.TMB59
import ym.TMB60
import ym.TMB61
import ym.TMB62
import ym.TMB63
import ym.TMB64
import ym.TMB65
import ym.TMB66
import ym.TMB67
import ym.TMB68
import ym.TMB69
import ym.TMB70
import ym.TMB71
import ym.TMB72
import ym.TMB73
import ym.TMB74
import ym.TMB75
import ym.TMB76
import ym.TMB77
import ym.TMB78
import ym.TMB79
import ym.TMB80
import ym.TMB81
import ym.TMB82
import ym.TMB83
import ym.TMB84
import ym.TMB85
import ym.TMB86
import ym.TMB87
import ym.TMB88
import ym.TMB89
import ym.TMB90
import ym.TMB91
import ym.TMB92
import ym.TMB93
import ym.TMB94
import ym.TMB95
import ym.TMB96
import ym.TMB97
import ym.TMB98
import ym.TMB99
import ym.TMB100
import ym.TMB101
import ym.TMB102
import ym.TMB103
import ym.TMB104
import ym.TMB105
import ym.TMB106
import ym.TMB107
import ym.TMB108
import ym.TMB109
import ym.TMB110
import ym.TMB111
import ym.TMB112
import ym.TMB113
import ym.TMB114
import ym.TMB115
import ym.TMB116
import ym.TMB117
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace TMCoverAll

open YMChain SU2Char TMCover MigdalCone LinkIntegral

def allMs : List Model := TMB0.ms ++ TMB1.ms ++ TMB2.ms ++ TMB3.ms ++ TMB4.ms ++ TMB5.ms ++ TMB6.ms ++ TMB7.ms ++ TMB8.ms ++ TMB9.ms ++ TMB10.ms ++ TMB11.ms ++ TMB12.ms ++ TMB13.ms ++ TMB14.ms ++ TMB15.ms ++ TMB16.ms ++ TMB17.ms ++ TMB18.ms ++ TMB19.ms ++ TMB20.ms ++ TMB21.ms ++ TMB22.ms ++ TMB23.ms ++ TMB24.ms ++ TMB25.ms ++ TMB26.ms ++ TMB27.ms ++ TMB28.ms ++ TMB29.ms ++ TMB30.ms ++ TMB31.ms ++ TMB32.ms ++ TMB33.ms ++ TMB34.ms ++ TMB35.ms ++ TMB36.ms ++ TMB37.ms ++ TMB38.ms ++ TMB39.ms ++ TMB40.ms ++ TMB41.ms ++ TMB42.ms ++ TMB43.ms ++ TMB44.ms ++ TMB45.ms ++ TMB46.ms ++ TMB47.ms ++ TMB48.ms ++ TMB49.ms ++ TMB50.ms ++ TMB51.ms ++ TMB52.ms ++ TMB53.ms ++ TMB54.ms ++ TMB55.ms ++ TMB56.ms ++ TMB57.ms ++ TMB58.ms ++ TMB59.ms ++ TMB60.ms ++ TMB61.ms ++ TMB62.ms ++ TMB63.ms ++ TMB64.ms ++ TMB65.ms ++ TMB66.ms ++ TMB67.ms ++ TMB68.ms ++ TMB69.ms ++ TMB70.ms ++ TMB71.ms ++ TMB72.ms ++ TMB73.ms ++ TMB74.ms ++ TMB75.ms ++ TMB76.ms ++ TMB77.ms ++ TMB78.ms ++ TMB79.ms ++ TMB80.ms ++ TMB81.ms ++ TMB82.ms ++ TMB83.ms ++ TMB84.ms ++ TMB85.ms ++ TMB86.ms ++ TMB87.ms ++ TMB88.ms ++ TMB89.ms ++ TMB90.ms ++ TMB91.ms ++ TMB92.ms ++ TMB93.ms ++ TMB94.ms ++ TMB95.ms ++ TMB96.ms ++ TMB97.ms ++ TMB98.ms ++ TMB99.ms ++ TMB100.ms ++ TMB101.ms ++ TMB102.ms ++ TMB103.ms ++ TMB104.ms ++ TMB105.ms ++ TMB106.ms ++ TMB107.ms ++ TMB108.ms ++ TMB109.ms ++ TMB110.ms ++ TMB111.ms ++ TMB112.ms ++ TMB113.ms ++ TMB114.ms ++ TMB115.ms ++ TMB116.ms ++ TMB117.ms

theorem all_ok : allC 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376 12 10 29 allMs = true := by
  show allC 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376 12 10 29 (TMB0.ms ++ TMB1.ms ++ TMB2.ms ++ TMB3.ms ++ TMB4.ms ++ TMB5.ms ++ TMB6.ms ++ TMB7.ms ++ TMB8.ms ++ TMB9.ms ++ TMB10.ms ++ TMB11.ms ++ TMB12.ms ++ TMB13.ms ++ TMB14.ms ++ TMB15.ms ++ TMB16.ms ++ TMB17.ms ++ TMB18.ms ++ TMB19.ms ++ TMB20.ms ++ TMB21.ms ++ TMB22.ms ++ TMB23.ms ++ TMB24.ms ++ TMB25.ms ++ TMB26.ms ++ TMB27.ms ++ TMB28.ms ++ TMB29.ms ++ TMB30.ms ++ TMB31.ms ++ TMB32.ms ++ TMB33.ms ++ TMB34.ms ++ TMB35.ms ++ TMB36.ms ++ TMB37.ms ++ TMB38.ms ++ TMB39.ms ++ TMB40.ms ++ TMB41.ms ++ TMB42.ms ++ TMB43.ms ++ TMB44.ms ++ TMB45.ms ++ TMB46.ms ++ TMB47.ms ++ TMB48.ms ++ TMB49.ms ++ TMB50.ms ++ TMB51.ms ++ TMB52.ms ++ TMB53.ms ++ TMB54.ms ++ TMB55.ms ++ TMB56.ms ++ TMB57.ms ++ TMB58.ms ++ TMB59.ms ++ TMB60.ms ++ TMB61.ms ++ TMB62.ms ++ TMB63.ms ++ TMB64.ms ++ TMB65.ms ++ TMB66.ms ++ TMB67.ms ++ TMB68.ms ++ TMB69.ms ++ TMB70.ms ++ TMB71.ms ++ TMB72.ms ++ TMB73.ms ++ TMB74.ms ++ TMB75.ms ++ TMB76.ms ++ TMB77.ms ++ TMB78.ms ++ TMB79.ms ++ TMB80.ms ++ TMB81.ms ++ TMB82.ms ++ TMB83.ms ++ TMB84.ms ++ TMB85.ms ++ TMB86.ms ++ TMB87.ms ++ TMB88.ms ++ TMB89.ms ++ TMB90.ms ++ TMB91.ms ++ TMB92.ms ++ TMB93.ms ++ TMB94.ms ++ TMB95.ms ++ TMB96.ms ++ TMB97.ms ++ TMB98.ms ++ TMB99.ms ++ TMB100.ms ++ TMB101.ms ++ TMB102.ms ++ TMB103.ms ++ TMB104.ms ++ TMB105.ms ++ TMB106.ms ++ TMB107.ms ++ TMB108.ms ++ TMB109.ms ++ TMB110.ms ++ TMB111.ms ++ TMB112.ms ++ TMB113.ms ++ TMB114.ms ++ TMB115.ms ++ TMB116.ms ++ TMB117.ms) = true
  simp only [allC_app, TMB0.ok, TMB1.ok, TMB2.ok, TMB3.ok, TMB4.ok, TMB5.ok, TMB6.ok, TMB7.ok, TMB8.ok, TMB9.ok, TMB10.ok, TMB11.ok, TMB12.ok, TMB13.ok, TMB14.ok, TMB15.ok, TMB16.ok, TMB17.ok, TMB18.ok, TMB19.ok, TMB20.ok, TMB21.ok, TMB22.ok, TMB23.ok, TMB24.ok, TMB25.ok, TMB26.ok, TMB27.ok, TMB28.ok, TMB29.ok, TMB30.ok, TMB31.ok, TMB32.ok, TMB33.ok, TMB34.ok, TMB35.ok, TMB36.ok, TMB37.ok, TMB38.ok, TMB39.ok, TMB40.ok, TMB41.ok, TMB42.ok, TMB43.ok, TMB44.ok, TMB45.ok, TMB46.ok, TMB47.ok, TMB48.ok, TMB49.ok, TMB50.ok, TMB51.ok, TMB52.ok, TMB53.ok, TMB54.ok, TMB55.ok, TMB56.ok, TMB57.ok, TMB58.ok, TMB59.ok, TMB60.ok, TMB61.ok, TMB62.ok, TMB63.ok, TMB64.ok, TMB65.ok, TMB66.ok, TMB67.ok, TMB68.ok, TMB69.ok, TMB70.ok, TMB71.ok, TMB72.ok, TMB73.ok, TMB74.ok, TMB75.ok, TMB76.ok, TMB77.ok, TMB78.ok, TMB79.ok, TMB80.ok, TMB81.ok, TMB82.ok, TMB83.ok, TMB84.ok, TMB85.ok, TMB86.ok, TMB87.ok, TMB88.ok, TMB89.ok, TMB90.ok, TMB91.ok, TMB92.ok, TMB93.ok, TMB94.ok, TMB95.ok, TMB96.ok, TMB97.ok, TMB98.ok, TMB99.ok, TMB100.ok, TMB101.ok, TMB102.ok, TMB103.ok, TMB104.ok, TMB105.ok, TMB106.ok, TMB107.ok, TMB108.ok, TMB109.ok, TMB110.ok, TMB111.ok, TMB112.ok, TMB113.ok, TMB114.ok, TMB115.ok, TMB116.ok, TMB117.ok]
  rfl

theorem all_contig : contig allMs = true := by decide +kernel

theorem first_eq : ∃ m ms, allMs = m :: ms ∧ m.1 = 1018517988167243043134222844204689080525734196832968125318070224677190649881668353091698688 + m.2.1 ∧ lastHi m ms = 4074071952668972172536891376818756322102936787331872501272280898708762599526673412366794752 := by
  refine ⟨_, _, rfl, ?_, ?_⟩ <;> decide +kernel

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- **The Migdal flow from the Wilson weight enters Cone(1/16) for every β ∈ [1, 4].** -/
theorem cover_mid (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (t : R) (ht1 : O.le (cN K 1018517988167243043134222844204689080525734196832968125318070224677190649881668353091698688) (K.mul (cN K 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376) t)) (ht2 : O.le (K.mul (cN K 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376) t) (cN K 4074071952668972172536891376818756322102936787331872501272280898708762599526673412366794752)) :
    ∃ k, ∀ j, ConeBound.Bd K O (pwR K h 4) 0 (K.one :: mkIt K O F 10 (WilsonCone.wl K O F t 29 11).tail (k + j)) := by
  obtain ⟨m, ms, e, e1, e2⟩ := first_eq
  have hc : allC 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376 12 10 29 (m :: ms) = true := by rw [← e]; exact all_ok
  have hg : contig (m :: ms) = true := by rw [← e]; exact all_contig
  apply cover_list K O F h1 h10 h hh h0 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376 12 10 29 (by decide) t ms m hc hg
  · rw [e1, cN_add]
    have := O.add_le_add _ _ _ _ ht1 (O.le_refl (cN K m.2.1))
    exact this
  · rw [e2]; exact ht2

end TMCoverAll

#print axioms TMCoverAll.cover_mid
