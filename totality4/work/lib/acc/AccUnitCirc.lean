/-
  lib/acc/AccUnitCirc.lean — T46 shared library, P vs NP cell 5' (round 1293, unit route for W66, circuit link).
  A depth-2 circuit of standard MOD_6 gates, large gates L and small gates G, whose top reads the number of gates on
  modulo 6 and computes the second count bit. A unit u = (ps, a, b) switches the positions ps from values a to
  values b. unit_circ: there are no eleven units (distinct positions, pairwise disjoint, every small gate ignoring one
  unit of each pair) such that every large gate has equal weight sums mod 6 on a and b for every unit (neutral), and
  every unit changes the number of ones by 1 mod 4 (csum b + 3 csum a = 1 mod 4), at an input x0 where all units
  are in state a. Pieces: AddInvU (effect of a unit is the same at two inputs), addInvU_step (via AccPatch.sq_patch),
  big_const (via AccUnitW.neutral_gW), convU (to AccUnitSem.SatU), then AccUnitSem.unit_sem.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccUnitW
import lib.acc.AccUnitSem
namespace LibAccUnitCirc
open LibMod (md md_add_mul md_add_l md_add_r)
open LibAccXm6W (cntW gW cntGW)
open LibAccSqAdd (wAt)
open LibAccPatch (ap ZeroOn NotIn Disj Sep ap_comm sq_patch)
open LibAccUnitW (mk wsum csum NotInL Nodup LtL notIn_mk len_ap unit_c neutral_gW)
open LibAccB2Walsh (cntB)
open LibAccFull1Chk (b2t)
open LibAccUnitSem (SatU unit_sem)

abbrev Unit := List Nat × (Nat → Bool) × (Nat → Bool)

def A (u : Unit) : List (Nat × Bool) := mk u.1 u.2.1
def B (u : Unit) : List (Nat × Bool) := mk u.1 u.2.2

/-- No position of ps lies in qs. -/
def DL (qs : List Nat) : List Nat → Prop
  | [] => True
  | i :: ps => NotInL i qs ∧ DL qs ps

/-- All positions of ps have weight 0. -/
def ZL (ws : List Nat) : List Nat → Prop
  | [] => True
  | i :: ps => wAt ws i = 0 ∧ ZL ws ps

def SepL (ps qs : List Nat) : List (List Nat × Nat) → Prop
  | [] => True
  | (ws, _) :: G => (ZL ws ps ∨ ZL ws qs) ∧ SepL ps qs G

/-- Every large gate is neutral on the unit. -/
def Neut (u : Unit) : List (List Nat × Nat) → Prop
  | [] => True
  | (ws, _) :: L => md 6 (wsum ws u.1 u.2.2) = md 6 (wsum ws u.1 u.2.1) ∧ Neut u L

/-- Conditions between u and each later unit. -/
def Hd (G : List (List Nat × Nat)) (u : Unit) : List Unit → Prop
  | [] => True
  | w :: ws => (DL w.1 u.1 ∧ DL u.1 w.1 ∧ SepL u.1 w.1 G) ∧ Hd G u ws

def PW (n : Nat) (L G : List (List Nat × Nat)) : List Unit → Prop
  | [] => True
  | u :: us => (Nodup u.1 ∧ LtL n u.1 ∧ Neut u L ∧ md 4 (csum u.1 u.2.2 + 3 * csum u.1 u.2.1) = 1) ∧ Hd G u us ∧ PW n L G us

def Zs (y : List Bool) : List Unit → Prop
  | [] => True
  | u :: us => ap y (A u) = y ∧ Zs y us

def TU (G : List (List Nat × Nat)) (u : Unit) (y : List Bool) : Nat := cntGW G (ap y (B u))
def FU (G : List (List Nat × Nat)) (u : Unit) (y : List Bool) : Nat := cntGW G (ap y (A u))

def AddInvU (G : List (List Nat × Nat)) (u : Unit) (y z : List Bool) : Prop := TU G u y + FU G u z = FU G u y + TU G u z

def AI (G : List (List Nat × Nat)) (x0 y : List Bool) : List Unit → Prop
  | [] => True
  | u :: us => AddInvU G u x0 y ∧ AI G x0 y us

def dU (G : List (List Nat × Nat)) (x0 : List Bool) : List Unit → List (Nat × Nat)
  | [] => []
  | u :: us => (md 6 (TU G u x0 + 5 * FU G u x0), 1) :: dU G x0 us

theorem disj_mk (f g : Nat → Bool) (qs : List Nat) : ∀ ps : List Nat, DL qs ps → Disj (mk qs g) (mk ps f)
  | [], _ => trivial
  | _ :: ps, h => ⟨notIn_mk _ g qs h.1, disj_mk f g qs ps h.2⟩

theorem zero_mk (ws : List Nat) (f : Nat → Bool) : ∀ ps : List Nat, ZL ws ps → ZeroOn ws (mk ps f)
  | [], _ => trivial
  | _ :: ps, h => ⟨h.1, zero_mk ws f ps h.2⟩

theorem sep_mk (u w : Unit) : ∀ G : List (List Nat × Nat), SepL u.1 w.1 G → Sep (A u) (B u) (A w) (B w) G
  | [], _ => trivial
  | (ws, _) :: G, h => by
    refine ⟨?_, sep_mk u w G h.2⟩
    cases h.1 with
    | inl h1 => exact Or.inl ⟨zero_mk ws _ _ h1, zero_mk ws _ _ h1⟩
    | inr h2 => exact Or.inr ⟨zero_mk ws _ _ h2, zero_mk ws _ _ h2⟩

theorem addInvU_refl (G : List (List Nat × Nat)) (u : Unit) (y : List Bool) : AddInvU G u y y := Nat.add_comm _ _

theorem addInvU_trans (G : List (List Nat × Nat)) (u : Unit) (y z w : List Bool) (h1 : AddInvU G u y z)
    (h2 : AddInvU G u z w) : AddInvU G u y w := by
  unfold AddInvU at *
  apply LibAccPairDelta.add_rc _ _ (FU G u z + TU G u z)
  have e : TU G u y + FU G u w + (FU G u z + TU G u z) = (TU G u y + FU G u z) + (TU G u z + FU G u w) := by lib_nat
  have e' : FU G u y + TU G u w + (FU G u z + TU G u z) = (FU G u y + TU G u z) + (FU G u z + TU G u w) := by lib_nat
  rw [e, e', h1, h2]

/-- Switching unit u at y (both u and w in state a) keeps the effect of w. -/
theorem addInvU_step (G : List (List Nat × Nat)) (u w : Unit) (y : List Bool) (hu : ap y (A u) = y) (hw : ap y (A w) = y)
    (h1 : DL w.1 u.1) (hs : SepL u.1 w.1 G) : AddInvU G w y (ap y (B u)) := by
  have s := sq_patch (A u) (B u) (A w) (B w) y (disj_mk _ _ _ _ h1) (disj_mk _ _ _ _ h1) (disj_mk _ _ _ _ h1)
    (disj_mk _ _ _ _ h1) G (sep_mk u w G hs)
  rw [hu] at s
  rw [hw] at s
  unfold AddInvU TU FU
  rw [hw]
  exact (Nat.add_comm _ _).trans (s.symm.trans (Nat.add_comm _ _))

theorem zs_step (G : List (List Nat × Nat)) (u : Unit) (y : List Bool) (hu : ap y (A u) = y) : ∀ us : List Unit, Hd G u us → Zs y us → Zs (ap y (B u)) us
  | [], _, _ => trivial
  | w :: ws, h, hz => ⟨by rw [ap_comm (A w) (B u) y (disj_mk _ _ _ _ h.1.1), hz.1], zs_step G u y hu ws h.2 hz.2⟩

theorem ai_step (G : List (List Nat × Nat)) (x0 : List Bool) (u : Unit) (y : List Bool) (hu : ap y (A u) = y) :
    ∀ us : List Unit, Hd G u us → Zs y us → AI G x0 y us → AI G x0 (ap y (B u)) us
  | [], _, _, _ => trivial
  | w :: ws, h, hz, ha =>
    ⟨addInvU_trans G w x0 y _ ha.1 (addInvU_step G u w y hu hz.1 h.1.1 h.1.2.2), ai_step G x0 u y hu ws h.2 hz.2 ha.2⟩

theorem big_const (u : Unit) (y : List Bool) (hd : Nodup u.1) (hl : LtL y.length u.1) :
    ∀ L : List (List Nat × Nat), Neut u L → cntGW L (ap y (B u)) = cntGW L (ap y (A u))
  | [], _ => rfl
  | (ws, c) :: L, h => by
    show cond (gW ws c (ap y (B u))) (cntGW L (ap y (B u)) + 1) (cntGW L (ap y (B u))) =
      cond (gW ws c (ap y (A u))) (cntGW L (ap y (A u)) + 1) (cntGW L (ap y (A u)))
    have e : gW ws c (ap y (B u)) = gW ws c (ap y (A u)) := neutral_gW ws c u.1 u.2.1 u.2.2 y hd hl h.1
    rw [e, big_const u y hd hl L h.2]

theorem six_pos : 0 < 6 := Nat.succ_pos 5
theorem four_pos : 0 < 4 := Nat.succ_pos 3

theorem md_step (T F T0 F0 v : Nat) (h : T0 + F = F0 + T) (hv : md 6 v = md 6 F) :
    md 6 (v + md 6 (T0 + 5 * F0)) = md 6 T := by
  rw [md_add_r six_pos, ← md_add_l six_pos, hv, md_add_l six_pos,
    show F + (T0 + 5 * F0) = (T0 + F) + 5 * F0 by lib_nat, h, show F0 + T + 5 * F0 = T + 6 * F0 by lib_nat,
    md_add_mul six_pos]

theorem c_step (y : List Bool) (u : Unit) (hd : Nodup u.1) (hl : LtL y.length u.1) (hu : ap y (A u) = y)
    (he : md 4 (csum u.1 u.2.2 + 3 * csum u.1 u.2.1) = 1) (c : Nat) (hc : md 4 c = md 4 (cntB y)) :
    md 4 (c + 1) = md 4 (cntB (ap y (B u))) := by
  have k := unit_c u.1 u.2.1 u.2.2 y hd hl
  have k' : cntB (ap y (B u)) + csum u.1 u.2.1 = cntB y + csum u.1 u.2.2 := by
    have e : ap y (mk u.1 u.2.1) = y := hu
    rw [e] at k; exact k
  generalize cntB (ap y (B u)) = X at k'
  generalize csum u.1 u.2.1 = a at k' he
  generalize csum u.1 u.2.2 = b at k' he
  have q : md 4 (X + 4 * a) = md 4 (cntB y + (b + 3 * a)) := by
    rw [show X + 4 * a = (X + a) + 3 * a by lib_nat, k', show cntB y + b + 3 * a = cntB y + (b + 3 * a) by lib_nat]
  rw [md_add_mul four_pos, ← md_add_r four_pos, he] at q
  rw [← md_add_l four_pos, hc, md_add_l four_pos]
  exact q.symm

theorem convU (n : Nat) (L G : List (List Nat × Nat)) (psi : Nat → Bool) (x0 : List Bool) (K : Nat)
    (hc : ∀ x : List Bool, x.length = n → psi (md 6 (cntGW L x + cntGW G x)) = b2t (cntB x)) :
    ∀ (us : List Unit) (y : List Bool) (v c : Nat), PW n L G us → y.length = n → cntGW L y = K → Zs y us →
      AI G x0 y us → md 6 v = md 6 (cntGW G y) → md 4 c = md 4 (cntB y) →
      SatU (fun t => psi (md 6 (t + K))) (dU G x0 us) v c
  | [], y, v, c, _, hy, hK, _, _, hv, hcc => by
    show psi (md 6 (md 6 v + K)) = b2t c
    rw [md_add_l six_pos, LibMod.md_add six_pos v K, hv, ← LibMod.md_add six_pos,
      show cntGW G y + K = cntGW L y + cntGW G y by rw [hK]; exact Nat.add_comm _ _, hc y hy]
    exact (LibAccUnitSem.b2t_congr (cntB y) c hcc).symm
  | u :: us, y, v, c, hp, hy, hK, hz, ha, hv, hcc => by
    have hl : LtL y.length u.1 := by rw [hy]; exact hp.1.2.1
    refine ⟨convU n L G psi x0 K hc us y v c hp.2.2 hy hK hz.2 ha.2 hv hcc, ?_⟩
    refine convU n L G psi x0 K hc us (ap y (B u)) _ _ hp.2.2 (by rw [len_ap]; exact hy)
      (by rw [big_const u y hp.1.1 hl L hp.1.2.2.1, hz.1]; exact hK)
      (zs_step G u y hz.1 us hp.2.1 hz.2) (ai_step G x0 u y hz.1 us hp.2.1 hz.2 ha.2) ?_
      (c_step y u hp.1.1 hl hz.1 hp.1.2.2.2 c hcc)
    have h := ha.1
    unfold AddInvU TU FU at h
    rw [hz.1] at h
    exact md_step _ _ _ _ v h hv

theorem len_dU (G : List (List Nat × Nat)) (x0 : List Bool) : ∀ us : List Unit, (dU G x0 us).length = us.length
  | [] => rfl
  | _ :: us => congrArg Nat.succ (len_dU G x0 us)

theorem e1_dU (G : List (List Nat × Nat)) (x0 : List Bool) : ∀ us : List Unit, LibAccUnitSem.AllE1 (dU G x0 us)
  | [] => trivial
  | _ :: us => ⟨rfl, e1_dU G x0 us⟩

theorem ai_refl (G : List (List Nat × Nat)) (x0 : List Bool) : ∀ us : List Unit, AI G x0 x0 us
  | [] => trivial
  | u :: us => ⟨addInvU_refl G u x0, ai_refl G x0 us⟩

/-- **unit_circ.** -/
theorem unit_circ (n : Nat) (L G : List (List Nat × Nat)) (psi : Nat → Bool)
    (hc : ∀ x : List Bool, x.length = n → psi (md 6 (cntGW L x + cntGW G x)) = b2t (cntB x))
    (x0 : List Bool) (hx : x0.length = n) (us : List Unit) (hl : us.length = 11) (hp : PW n L G us) (hz : Zs x0 us) :
    False :=
  unit_sem (fun t => psi (md 6 (t + cntGW L x0))) (dU G x0 us) (by rw [len_dU]; exact hl) (e1_dU G x0 us)
    (cntGW G x0) (cntB x0)
    (convU n L G psi x0 (cntGW L x0) hc us x0 (cntGW G x0) (cntB x0) hp hx rfl hz (ai_refl G x0 us) rfl rfl)

end LibAccUnitCirc

#print axioms LibAccUnitCirc.disj_mk
#print axioms LibAccUnitCirc.zero_mk
#print axioms LibAccUnitCirc.sep_mk
#print axioms LibAccUnitCirc.addInvU_refl
#print axioms LibAccUnitCirc.addInvU_trans
#print axioms LibAccUnitCirc.addInvU_step
#print axioms LibAccUnitCirc.zs_step
#print axioms LibAccUnitCirc.ai_step
#print axioms LibAccUnitCirc.big_const
#print axioms LibAccUnitCirc.six_pos
#print axioms LibAccUnitCirc.four_pos
#print axioms LibAccUnitCirc.md_step
#print axioms LibAccUnitCirc.c_step
#print axioms LibAccUnitCirc.convU
#print axioms LibAccUnitCirc.len_dU
#print axioms LibAccUnitCirc.e1_dU
#print axioms LibAccUnitCirc.ai_refl
#print axioms LibAccUnitCirc.unit_circ
