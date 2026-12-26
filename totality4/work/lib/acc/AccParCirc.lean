/-
  lib/acc/AccParCirc.lean — T46 shared library, P vs NP cell 5' (round 1319, parity-tracking units, circuit link).
  Large gates come with a bit delta (as a number d): a unit u is d-tracking on gate (ws, c, d) when the weight sum of
  the gate on the unit positions changes by 3 d mod 6 between states a and b (the mod-3 part is unchanged and the
  mod-2 part flips exactly when d is odd). par_circ: no depth-2 circuit of MOD_6 gates whose top reads the number of
  gates on mod 6 computes the second count bit if there are eleven units (pairwise conditions as in
  AccUnitCirc.unit_circ, count steps 1 mod 4) that are d-tracking on every large gate. Each large gate is then a
  function of the parity of the number of switched units (invariant Inv), the large-gate total is HL c with period 6
  in c, and AccSymLSem.symL applies. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccUnitCirc
namespace LibAccParCirc
open LibMod (md md_add_mul md_add_l md_add_r)
open LibAccXm6W (cntW gW cntGW)
open LibAccPatch (ap)
open LibAccUnitW (mk wsum csum Nodup LtL len_ap unit_w gW_gval gval_md)
open LibAccB2Walsh (cntB)
open LibAccFull1Chk (b2t)
open LibAccSymLSem (Sat3 symL)
open LibAccIndep6Sem (AllLt)
open LibAccUnitCirc (A B Hd Zs TU FU AI AddInvU zs_step ai_step md_step c_step ai_refl six_pos)

/-- A large gate with its tracking bit: (weights, constant, d). -/
abbrev GD := List Nat × Nat × Nat

abbrev UnitC := LibAccUnitCirc.Unit

def prj : List GD → List (List Nat × Nat)
  | [] => []
  | g :: L => (g.1, g.2.1) :: prj L

def NeutD (u : UnitC) : List GD → Prop
  | [] => True
  | g :: L => md 6 (wsum g.1 u.1 u.2.2) = md 6 (wsum g.1 u.1 u.2.1 + 3 * g.2.2) ∧ NeutD u L

def PWD (n : Nat) (L : List GD) (G : List (List Nat × Nat)) : List UnitC → Prop
  | [] => True
  | u :: us => (Nodup u.1 ∧ LtL n u.1 ∧ NeutD u L ∧ md 4 (csum u.1 u.2.2 + 3 * csum u.1 u.2.1) = 1) ∧ Hd G u us ∧
      PWD n L G us

/-- Every large gate: weight sum at y plus 3 d c agrees mod 6 with its value at x0, c0. -/
def Inv (x0 : List Bool) (c0 : Nat) (y : List Bool) (c : Nat) : List GD → Prop
  | [] => True
  | g :: L => md 6 (cntW g.1 y + 3 * g.2.2 * c) = md 6 (cntW g.1 x0 + 3 * g.2.2 * c0) ∧ Inv x0 c0 y c L

/-- Large-gate total as a function of c. -/
def HL (x0 : List Bool) (c0 : Nat) : List GD → Nat → Nat
  | [], _ => 0
  | g :: L, c => cond (LibAccSymLCirc.gval (cntW g.1 x0 + 3 * g.2.2 * c0 + 3 * g.2.2 * c + g.2.1)) (HL x0 c0 L c + 1) (HL x0 c0 L c)

def dsP (G : List (List Nat × Nat)) (x0 : List Bool) : List UnitC → List Nat
  | [] => []
  | u :: us => md 6 (TU G u x0 + 5 * FU G u x0) :: dsP G x0 us

theorem md6_cancel (X Y a : Nat) (h : md 6 (X + a) = md 6 (Y + a)) : md 6 X = md 6 Y := by
  have e1 : md 6 X = md 6 (X + a + 5 * a) := by
    rw [show X + a + 5 * a = X + 6 * a by lib_nat, md_add_mul six_pos]
  have e2 : md 6 Y = md 6 (Y + a + 5 * a) := by
    rw [show Y + a + 5 * a = Y + 6 * a by lib_nat, md_add_mul six_pos]
  rw [e1, e2, ← md_add_l six_pos, h, md_add_l six_pos]

theorem hl6 (x0 : List Bool) (c0 : Nat) : ∀ (L : List GD) (c : Nat), HL x0 c0 L (c + 6) = HL x0 c0 L c
  | [], _ => rfl
  | g :: L, c => by
    unfold HL
    rw [hl6 x0 c0 L c]
    have e : cntW g.1 x0 + 3 * g.2.2 * c0 + 3 * g.2.2 * (c + 6) + g.2.1 =
        (cntW g.1 x0 + 3 * g.2.2 * c0 + 3 * g.2.2 * c + g.2.1) + 6 * (3 * g.2.2) := by
      generalize cntW g.1 x0 = X
      generalize g.2.2 = d
      generalize g.2.1 = k
      lib_nat
    rw [e, LibAccSymLCirc.gval6]

theorem hl_eq (x0 : List Bool) (c0 : Nat) (y : List Bool) (c : Nat) : ∀ L : List GD, Inv x0 c0 y c L →
    cntGW (prj L) y = HL x0 c0 L c
  | [], _ => rfl
  | g :: L, h => by
    show cond (gW g.1 g.2.1 y) (cntGW (prj L) y + 1) (cntGW (prj L) y) = _
    unfold HL
    rw [hl_eq x0 c0 y c L h.2]
    have e : gW g.1 g.2.1 y = LibAccSymLCirc.gval (cntW g.1 x0 + 3 * g.2.2 * c0 + 3 * g.2.2 * c + g.2.1) := by
      rw [gW_gval, gval_md, gval_md (cntW g.1 x0 + _ + _ + _)]
      refine congrArg LibAccSymLCirc.gval ?_
      have h1 := h.1
      have q : md 6 (cntW g.1 y + 3 * g.2.2 * c + (3 * g.2.2 * c + g.2.1)) =
          md 6 (cntW g.1 x0 + 3 * g.2.2 * c0 + (3 * g.2.2 * c + g.2.1)) := by
        rw [← md_add_l six_pos, h1, md_add_l six_pos]
      have r1 : cntW g.1 y + 3 * g.2.2 * c + (3 * g.2.2 * c + g.2.1) = (cntW g.1 y + g.2.1) + 6 * (g.2.2 * c) := by
        generalize cntW g.1 y = X
        generalize g.2.2 = d
        generalize g.2.1 = k
        lib_nat
      have r2 : cntW g.1 x0 + 3 * g.2.2 * c0 + (3 * g.2.2 * c + g.2.1) = cntW g.1 x0 + 3 * g.2.2 * c0 + 3 * g.2.2 * c + g.2.1 := by
        generalize cntW g.1 x0 = X
        generalize g.2.2 = d
        generalize g.2.1 = k
        lib_nat
      rw [r1, md_add_mul six_pos, r2] at q
      exact q
    rw [e]

theorem inv_step (x0 : List Bool) (c0 : Nat) (u : UnitC) (y : List Bool) (c : Nat) (hd : Nodup u.1) (hl : LtL y.length u.1)
    (hu : ap y (A u) = y) : ∀ L : List GD, NeutD u L → Inv x0 c0 y c L → Inv x0 c0 (ap y (B u)) (c + 1) L
  | [], _, _ => trivial
  | g :: L, hn, hi => by
    refine ⟨?_, inv_step x0 c0 u y c hd hl hu L hn.2 hi.2⟩
    have k := unit_w g.1 u.1 u.2.1 u.2.2 y hd hl
    have k' : cntW g.1 (ap y (B u)) + wsum g.1 u.1 u.2.1 = cntW g.1 y + wsum g.1 u.1 u.2.2 := by
      have e : ap y (mk u.1 u.2.1) = y := hu
      rw [e] at k; exact k
    have s : md 6 (cntW g.1 (ap y (B u)) + wsum g.1 u.1 u.2.1) = md 6 (cntW g.1 y + 3 * g.2.2 + wsum g.1 u.1 u.2.1) := by
      rw [k', ← md_add_r six_pos, hn.1, md_add_r six_pos]
      generalize cntW g.1 y = X
      generalize wsum g.1 u.1 u.2.1 = W
      generalize g.2.2 = d
      rw [show X + (W + 3 * d) = X + 3 * d + W by lib_nat]
    have s2 := md6_cancel _ _ _ s
    rw [← hi.1]
    have t : cntW g.1 (ap y (B u)) + 3 * g.2.2 * (c + 1) = cntW g.1 (ap y (B u)) + (3 * g.2.2 * c + 3 * g.2.2) := by
      generalize cntW g.1 (ap y (B u)) = X
      generalize g.2.2 = d
      lib_nat
    rw [t, ← md_add_l six_pos, s2, md_add_l six_pos]
    have t2 : cntW g.1 y + 3 * g.2.2 + (3 * g.2.2 * c + 3 * g.2.2) = (cntW g.1 y + 3 * g.2.2 * c) + 6 * g.2.2 := by
      generalize cntW g.1 y = X
      generalize g.2.2 = d
      lib_nat
    rw [t2, md_add_mul six_pos]

theorem inv_refl (x0 : List Bool) (c0 : Nat) : ∀ L : List GD, Inv x0 c0 x0 c0 L
  | [] => trivial
  | _ :: L => ⟨rfl, inv_refl x0 c0 L⟩

theorem convP (n : Nat) (L : List GD) (G : List (List Nat × Nat)) (psi : Nat → Bool) (x0 : List Bool) (c0 : Nat)
    (hc : ∀ x : List Bool, x.length = n → psi (md 6 (cntGW (prj L) x + cntGW G x)) = b2t (cntB x)) :
    ∀ (us : List UnitC) (y : List Bool) (v c : Nat), PWD n L G us → y.length = n → Inv x0 c0 y c L → Zs y us →
      AI G x0 y us → md 6 v = md 6 (cntGW G y) → md 4 c = md 4 (cntB y) →
      Sat3 (HL x0 c0 L) psi (dsP G x0 us) v c
  | [], y, v, c, _, hy, hI, _, _, hv, hcc => by
    show psi (md 6 (v + HL x0 c0 L c)) = b2t c
    rw [← hl_eq x0 c0 y c L hI, ← md_add_l six_pos, hv, md_add_l six_pos,
      show cntGW G y + cntGW (prj L) y = cntGW (prj L) y + cntGW G y from Nat.add_comm _ _, hc y hy]
    exact (LibAccUnitSem.b2t_congr (cntB y) c hcc).symm
  | u :: us, y, v, c, hp, hy, hI, hz, ha, hv, hcc => by
    have hl : LtL y.length u.1 := by rw [hy]; exact hp.1.2.1
    refine ⟨convP n L G psi x0 c0 hc us y v c hp.2.2 hy hI hz.2 ha.2 hv hcc, ?_⟩
    refine convP n L G psi x0 c0 hc us (ap y (B u)) _ _ hp.2.2 (by rw [len_ap]; exact hy)
      (inv_step x0 c0 u y c hp.1.1 hl hz.1 L hp.1.2.2.1 hI)
      (zs_step G u y hz.1 us hp.2.1 hz.2) (ai_step G x0 u y hz.1 us hp.2.1 hz.2 ha.2) ?_
      (c_step y u hp.1.1 hl hz.1 hp.1.2.2.2 c hcc)
    have h := ha.1
    unfold AddInvU TU FU at h
    rw [hz.1] at h
    exact md_step _ _ _ _ v h hv

theorem len_dsP (G : List (List Nat × Nat)) (x0 : List Bool) : ∀ us : List UnitC, (dsP G x0 us).length = us.length
  | [] => rfl
  | _ :: us => congrArg Nat.succ (len_dsP G x0 us)

theorem lt_dsP (G : List (List Nat × Nat)) (x0 : List Bool) : ∀ us : List UnitC, AllLt (dsP G x0 us)
  | [] => trivial
  | _ :: us => ⟨LibMod.md_lt six_pos _, lt_dsP G x0 us⟩

/-- **par_circ.** -/
theorem par_circ (n : Nat) (L : List GD) (G : List (List Nat × Nat)) (psi : Nat → Bool)
    (hc : ∀ x : List Bool, x.length = n → psi (md 6 (cntGW (prj L) x + cntGW G x)) = b2t (cntB x))
    (x0 : List Bool) (hx : x0.length = n) (us : List UnitC) (hl : us.length = 11) (hp : PWD n L G us) (hz : Zs x0 us) :
    False :=
  symL (HL x0 (cntB x0) L) (hl6 x0 (cntB x0) L) psi (dsP G x0 us) (by rw [len_dsP]; exact hl) (lt_dsP G x0 us)
    (cntGW G x0) (cntB x0)
    (convP n L G psi x0 (cntB x0) hc us x0 (cntGW G x0) (cntB x0) hp hx (inv_refl x0 (cntB x0) L) hz (ai_refl G x0 us)
      rfl rfl)

end LibAccParCirc

#print axioms LibAccParCirc.md6_cancel
#print axioms LibAccParCirc.hl6
#print axioms LibAccParCirc.hl_eq
#print axioms LibAccParCirc.inv_step
#print axioms LibAccParCirc.inv_refl
#print axioms LibAccParCirc.convP
#print axioms LibAccParCirc.len_dsP
#print axioms LibAccParCirc.lt_dsP
#print axioms LibAccParCirc.par_circ
