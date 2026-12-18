/-
  ym/TMCoverPA — T45, B1q: every t ∈ [1/2, 2/1] (β = 2t). 118 staged Taylor-model certificates (cert/cover_gen.py,
  cert/emit_staged.py, kernel-checked on Kamiak), contiguous over S t ∈ [LO, HI], S = 2^300, degree 12, base truncation Kk = 29, start padding S·ε = 105312291668557186697918027683670432318895095400549111254310977536; valid for every truncation within the tail.
  Lean 4 core only, no axioms.
-/
import ym.TMP0
import ym.TMP1
import ym.TMP2
import ym.TMP3
import ym.TMP4
import ym.TMP5
import ym.TMP6
import ym.TMP7
import ym.TMP8
import ym.TMP9
import ym.TMP10
import ym.TMP11
import ym.TMP12
import ym.TMP13
import ym.TMP14
import ym.TMP15
import ym.TMP16
import ym.TMP17
import ym.TMP18
import ym.TMP19
import ym.TMP20
import ym.TMP21
import ym.TMP22
import ym.TMP23
import ym.TMP24
import ym.TMP25
import ym.TMP26
import ym.TMP27
import ym.TMP28
import ym.TMP29
import ym.TMP30
import ym.TMP31
import ym.TMP32
import ym.TMP33
import ym.TMP34
import ym.TMP35
import ym.TMP36
import ym.TMP37
import ym.TMP38
import ym.TMP39
import ym.TMP40
import ym.TMP41
import ym.TMP42
import ym.TMP43
import ym.TMP44
import ym.TMP45
import ym.TMP46
import ym.TMP47
import ym.TMP48
import ym.TMP49
import ym.TMP50
import ym.TMP51
import ym.TMP52
import ym.TMP53
import ym.TMP54
import ym.TMP55
import ym.TMP56
import ym.TMP57
import ym.TMP58
import ym.TMP59
import ym.TMP60
import ym.TMP61
import ym.TMP62
import ym.TMP63
import ym.TMP64
import ym.TMP65
import ym.TMP66
import ym.TMP67
import ym.TMP68
import ym.TMP69
import ym.TMP70
import ym.TMP71
import ym.TMP72
import ym.TMP73
import ym.TMP74
import ym.TMP75
import ym.TMP76
import ym.TMP77
import ym.TMP78
import ym.TMP79
import ym.TMP80
import ym.TMP81
import ym.TMP82
import ym.TMP83
import ym.TMP84
import ym.TMP85
import ym.TMP86
import ym.TMP87
import ym.TMP88
import ym.TMP89
import ym.TMP90
import ym.TMP91
import ym.TMP92
import ym.TMP93
import ym.TMP94
import ym.TMP95
import ym.TMP96
import ym.TMP97
import ym.TMP98
import ym.TMP99
import ym.TMP100
import ym.TMP101
import ym.TMP102
import ym.TMP103
import ym.TMP104
import ym.TMP105
import ym.TMP106
import ym.TMP107
import ym.TMP108
import ym.TMP109
import ym.TMP110
import ym.TMP111
import ym.TMP112
import ym.TMP113
import ym.TMP114
import ym.TMP115
import ym.TMP116
import ym.TMP117
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace TMCoverPA

open YMChain SU2Char TMCover TMCoverT MigdalCone LinkIntegral

def allMs : List Model := TMP0.ms ++ TMP1.ms ++ TMP2.ms ++ TMP3.ms ++ TMP4.ms ++ TMP5.ms ++ TMP6.ms ++ TMP7.ms ++ TMP8.ms ++ TMP9.ms ++ TMP10.ms ++ TMP11.ms ++ TMP12.ms ++ TMP13.ms ++ TMP14.ms ++ TMP15.ms ++ TMP16.ms ++ TMP17.ms ++ TMP18.ms ++ TMP19.ms ++ TMP20.ms ++ TMP21.ms ++ TMP22.ms ++ TMP23.ms ++ TMP24.ms ++ TMP25.ms ++ TMP26.ms ++ TMP27.ms ++ TMP28.ms ++ TMP29.ms ++ TMP30.ms ++ TMP31.ms ++ TMP32.ms ++ TMP33.ms ++ TMP34.ms ++ TMP35.ms ++ TMP36.ms ++ TMP37.ms ++ TMP38.ms ++ TMP39.ms ++ TMP40.ms ++ TMP41.ms ++ TMP42.ms ++ TMP43.ms ++ TMP44.ms ++ TMP45.ms ++ TMP46.ms ++ TMP47.ms ++ TMP48.ms ++ TMP49.ms ++ TMP50.ms ++ TMP51.ms ++ TMP52.ms ++ TMP53.ms ++ TMP54.ms ++ TMP55.ms ++ TMP56.ms ++ TMP57.ms ++ TMP58.ms ++ TMP59.ms ++ TMP60.ms ++ TMP61.ms ++ TMP62.ms ++ TMP63.ms ++ TMP64.ms ++ TMP65.ms ++ TMP66.ms ++ TMP67.ms ++ TMP68.ms ++ TMP69.ms ++ TMP70.ms ++ TMP71.ms ++ TMP72.ms ++ TMP73.ms ++ TMP74.ms ++ TMP75.ms ++ TMP76.ms ++ TMP77.ms ++ TMP78.ms ++ TMP79.ms ++ TMP80.ms ++ TMP81.ms ++ TMP82.ms ++ TMP83.ms ++ TMP84.ms ++ TMP85.ms ++ TMP86.ms ++ TMP87.ms ++ TMP88.ms ++ TMP89.ms ++ TMP90.ms ++ TMP91.ms ++ TMP92.ms ++ TMP93.ms ++ TMP94.ms ++ TMP95.ms ++ TMP96.ms ++ TMP97.ms ++ TMP98.ms ++ TMP99.ms ++ TMP100.ms ++ TMP101.ms ++ TMP102.ms ++ TMP103.ms ++ TMP104.ms ++ TMP105.ms ++ TMP106.ms ++ TMP107.ms ++ TMP108.ms ++ TMP109.ms ++ TMP110.ms ++ TMP111.ms ++ TMP112.ms ++ TMP113.ms ++ TMP114.ms ++ TMP115.ms ++ TMP116.ms ++ TMP117.ms

theorem all_ok : allCP 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376 12 10 29 105312291668557186697918027683670432318895095400549111254310977536 allMs = true := by
  show allCP 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376 12 10 29 105312291668557186697918027683670432318895095400549111254310977536 (TMP0.ms ++ TMP1.ms ++ TMP2.ms ++ TMP3.ms ++ TMP4.ms ++ TMP5.ms ++ TMP6.ms ++ TMP7.ms ++ TMP8.ms ++ TMP9.ms ++ TMP10.ms ++ TMP11.ms ++ TMP12.ms ++ TMP13.ms ++ TMP14.ms ++ TMP15.ms ++ TMP16.ms ++ TMP17.ms ++ TMP18.ms ++ TMP19.ms ++ TMP20.ms ++ TMP21.ms ++ TMP22.ms ++ TMP23.ms ++ TMP24.ms ++ TMP25.ms ++ TMP26.ms ++ TMP27.ms ++ TMP28.ms ++ TMP29.ms ++ TMP30.ms ++ TMP31.ms ++ TMP32.ms ++ TMP33.ms ++ TMP34.ms ++ TMP35.ms ++ TMP36.ms ++ TMP37.ms ++ TMP38.ms ++ TMP39.ms ++ TMP40.ms ++ TMP41.ms ++ TMP42.ms ++ TMP43.ms ++ TMP44.ms ++ TMP45.ms ++ TMP46.ms ++ TMP47.ms ++ TMP48.ms ++ TMP49.ms ++ TMP50.ms ++ TMP51.ms ++ TMP52.ms ++ TMP53.ms ++ TMP54.ms ++ TMP55.ms ++ TMP56.ms ++ TMP57.ms ++ TMP58.ms ++ TMP59.ms ++ TMP60.ms ++ TMP61.ms ++ TMP62.ms ++ TMP63.ms ++ TMP64.ms ++ TMP65.ms ++ TMP66.ms ++ TMP67.ms ++ TMP68.ms ++ TMP69.ms ++ TMP70.ms ++ TMP71.ms ++ TMP72.ms ++ TMP73.ms ++ TMP74.ms ++ TMP75.ms ++ TMP76.ms ++ TMP77.ms ++ TMP78.ms ++ TMP79.ms ++ TMP80.ms ++ TMP81.ms ++ TMP82.ms ++ TMP83.ms ++ TMP84.ms ++ TMP85.ms ++ TMP86.ms ++ TMP87.ms ++ TMP88.ms ++ TMP89.ms ++ TMP90.ms ++ TMP91.ms ++ TMP92.ms ++ TMP93.ms ++ TMP94.ms ++ TMP95.ms ++ TMP96.ms ++ TMP97.ms ++ TMP98.ms ++ TMP99.ms ++ TMP100.ms ++ TMP101.ms ++ TMP102.ms ++ TMP103.ms ++ TMP104.ms ++ TMP105.ms ++ TMP106.ms ++ TMP107.ms ++ TMP108.ms ++ TMP109.ms ++ TMP110.ms ++ TMP111.ms ++ TMP112.ms ++ TMP113.ms ++ TMP114.ms ++ TMP115.ms ++ TMP116.ms ++ TMP117.ms) = true
  simp only [allCP_app, TMP0.ok, TMP1.ok, TMP2.ok, TMP3.ok, TMP4.ok, TMP5.ok, TMP6.ok, TMP7.ok, TMP8.ok, TMP9.ok, TMP10.ok, TMP11.ok, TMP12.ok, TMP13.ok, TMP14.ok, TMP15.ok, TMP16.ok, TMP17.ok, TMP18.ok, TMP19.ok, TMP20.ok, TMP21.ok, TMP22.ok, TMP23.ok, TMP24.ok, TMP25.ok, TMP26.ok, TMP27.ok, TMP28.ok, TMP29.ok, TMP30.ok, TMP31.ok, TMP32.ok, TMP33.ok, TMP34.ok, TMP35.ok, TMP36.ok, TMP37.ok, TMP38.ok, TMP39.ok, TMP40.ok, TMP41.ok, TMP42.ok, TMP43.ok, TMP44.ok, TMP45.ok, TMP46.ok, TMP47.ok, TMP48.ok, TMP49.ok, TMP50.ok, TMP51.ok, TMP52.ok, TMP53.ok, TMP54.ok, TMP55.ok, TMP56.ok, TMP57.ok, TMP58.ok, TMP59.ok, TMP60.ok, TMP61.ok, TMP62.ok, TMP63.ok, TMP64.ok, TMP65.ok, TMP66.ok, TMP67.ok, TMP68.ok, TMP69.ok, TMP70.ok, TMP71.ok, TMP72.ok, TMP73.ok, TMP74.ok, TMP75.ok, TMP76.ok, TMP77.ok, TMP78.ok, TMP79.ok, TMP80.ok, TMP81.ok, TMP82.ok, TMP83.ok, TMP84.ok, TMP85.ok, TMP86.ok, TMP87.ok, TMP88.ok, TMP89.ok, TMP90.ok, TMP91.ok, TMP92.ok, TMP93.ok, TMP94.ok, TMP95.ok, TMP96.ok, TMP97.ok, TMP98.ok, TMP99.ok, TMP100.ok, TMP101.ok, TMP102.ok, TMP103.ok, TMP104.ok, TMP105.ok, TMP106.ok, TMP107.ok, TMP108.ok, TMP109.ok, TMP110.ok, TMP111.ok, TMP112.ok, TMP113.ok, TMP114.ok, TMP115.ok, TMP116.ok, TMP117.ok]
  rfl

theorem all_contig : contig allMs = true := by decide +kernel

theorem first_eq : ∃ m ms, allMs = m :: ms ∧ m.1 = 1018517988167243043134222844204689080525734196832968125318070224677190649881668353091698688 + m.2.1 ∧ lastHi m ms = 4074071952668972172536891376818756322102936787331872501272280898708762599526673412366794752 := by
  refine ⟨_, _, rfl, ?_, ?_⟩ <;> decide +kernel

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- **The Migdal flow from the Wilson weight enters Cone(1/16) for every t ∈ [1/2, 2/1].** -/
theorem cover_mid (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (t : R) (ht1 : O.le (cN K 1018517988167243043134222844204689080525734196832968125318070224677190649881668353091698688) (K.mul (cN K 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376) t)) (ht2 : O.le (K.mul (cN K 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376) t) (cN K 4074071952668972172536891376818756322102936787331872501272280898708762599526673412366794752))
    (ε : R) (hε : K.mul (cN K 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376) ε = cN K 105312291668557186697918027683670432318895095400549111254310977536) (Kk2 : Nat)
    (hlo : ∀ n, O.le (SU2CharExp.cS K O F t n (29 + 1)) (SU2CharExp.cS K O F t n (Kk2 + 1)))
    (hup : ∀ n, O.le (SU2CharExp.cS K O F t n (Kk2 + 1)) (K.add (SU2CharExp.cS K O F t n (29 + 1)) ε)) :
    ∃ k, ∀ j, ConeBound.Bd K O (pwR K h 4) 0 (K.one :: mkIt K O F 10 (WilsonCone.wl K O F t Kk2 11).tail (k + j)) := by
  obtain ⟨m, ms, e, e1, e2⟩ := first_eq
  have hc : allCP 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376 12 10 29 105312291668557186697918027683670432318895095400549111254310977536 (m :: ms) = true := by rw [← e]; exact all_ok
  have hg : contig (m :: ms) = true := by rw [← e]; exact all_contig
  apply cover_listT K O F h1 h10 h hh h0 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376 12 10 29 105312291668557186697918027683670432318895095400549111254310977536 (by decide) t ε hε Kk2 hlo hup ms m hc hg
  · rw [e1, cN_add]
    have := O.add_le_add _ _ _ _ ht1 (O.le_refl (cN K m.2.1))
    exact this
  · rw [e2]; exact ht2

end TMCoverPA

#print axioms TMCoverPA.cover_mid
