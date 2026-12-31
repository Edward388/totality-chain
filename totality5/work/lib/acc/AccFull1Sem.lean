/-
  lib/acc/AccFull1Sem.lean — T46 shared library, P vs NP cell 5' (round 1245, semantic part of the one-full-gate case).
  Sat2 cs ψ ds v c: for every subset S of the inputs with steps ds, ψ (md 6 (v + sum S + gt cs (c + |S|))) equals the
  second count bit b2t (c + |S|), where gt cs is the full weight-1 gate with threshold cs.
  full1: six steps below 6 give a contradiction. Steps are sorted first (sat_swap, sat_ins, sat_sort), then the
  12-block invariant (Inv, inv_step, inv_reach) is matched to AccFull1Chk.chk6 (allC_reach, uni_ok).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFull1Chk
import lib.acc.AccIndep6Sem
import lib.NatModBridge
namespace LibAccFull1Sem
open LibMod (md md_add_mul)
open LibAccIndep6Chk (B6 rotN orB meet e6)
open LibAccFull1Chk (S12 step b2t gt uni conf allCS allK allD allC st0 getS)
open LibAccIndep6Sem (OkB okB_or okB_mono okB_rotN okB_add or_true_cases band_true meet_ok six_pos AllLt)

/-- All subsets of the inputs with steps ds, from value v (small gates) and count c; the full weight-1 gate with
    threshold cs adds gt cs c; the top reads the total mod 6 and must give the second count bit b2t. -/
def Sat2 (cs : Nat) (ψ : Nat → Bool) : List Nat → Nat → Nat → Prop
  | [], v, c => ψ (md 6 (v + gt cs c)) = b2t c
  | d :: ds, v, c => Sat2 cs ψ ds v c ∧ Sat2 cs ψ ds (v + d) (c + 1)

theorem four_pos : 0 < 4 := Nat.succ_pos 3
theorem twelve_pos : 0 < 12 := Nat.succ_pos 11

theorem mod6_12 (c : Nat) : (c + 12) % 6 = c % 6 := by
  rw [LibNatMod.mod_eq_md six_pos, LibNatMod.mod_eq_md six_pos]; exact md_add_mul six_pos c 2

theorem mod4_12 (c : Nat) : (c + 12) % 4 = c % 4 := by
  rw [LibNatMod.mod_eq_md four_pos, LibNatMod.mod_eq_md four_pos]; exact md_add_mul four_pos c 3

theorem gt12 (cs c : Nat) : gt cs (c + 12) = gt cs c := by unfold gt; rw [mod6_12]

theorem b2t12 (c : Nat) : b2t (c + 12) = b2t c := by unfold b2t; rw [mod4_12]

/-- c + m and c mod 12 + m agree mod 6 and mod 4. -/
theorem mod6_red (c m : Nat) : (c + m) % 6 = (c % 12 + m) % 6 := by
  rw [LibNatMod.mod_eq_md six_pos, LibNatMod.mod_eq_md six_pos, LibNatMod.mod_eq_md twelve_pos]
  have e := LibMod.spec 12 c
  generalize md 12 c = r at *
  generalize LibMod.dv 12 c = q at *
  rw [e, show 12 * q + r + m = (r + m) + 6 * (2 * q) by lib_nat, md_add_mul six_pos]

theorem mod4_red (c m : Nat) : (c + m) % 4 = (c % 12 + m) % 4 := by
  rw [LibNatMod.mod_eq_md four_pos, LibNatMod.mod_eq_md four_pos, LibNatMod.mod_eq_md twelve_pos]
  have e := LibMod.spec 12 c
  generalize md 12 c = r at *
  generalize LibMod.dv 12 c = q at *
  rw [e, show 12 * q + r + m = (r + m) + 4 * (3 * q) by lib_nat, md_add_mul four_pos]

theorem gt_red (cs c m : Nat) : gt cs (c + m) = gt cs (c % 12 + m) := by unfold gt; rw [mod6_red]

theorem b2t_red (c m : Nat) : b2t (c + m) = b2t (c % 12 + m) := by unfold b2t; rw [mod4_red]

theorem sat_v6 (cs : Nat) (ψ : Nat → Bool) : ∀ (ds : List Nat) (u c : Nat), Sat2 cs ψ ds (u + 6) c → Sat2 cs ψ ds u c
  | [], u, c, h => by
    show ψ (md 6 (u + gt cs c)) = b2t c
    have h' : ψ (md 6 (u + 6 + gt cs c)) = b2t c := h
    rw [show u + 6 + gt cs c = (u + gt cs c) + 6 * 1 by lib_nat, md_add_mul six_pos] at h'; exact h'
  | d :: ds, u, c, h => ⟨sat_v6 cs ψ ds u c h.1,
      sat_v6 cs ψ ds (u + d) (c + 1) (by rw [show u + d + 6 = u + 6 + d by lib_nat]; exact h.2)⟩

theorem sat_c12 (cs : Nat) (ψ : Nat → Bool) : ∀ (ds : List Nat) (u c : Nat), Sat2 cs ψ ds u (c + 12) →
    Sat2 cs ψ ds u c
  | [], u, c, h => by
    show ψ (md 6 (u + gt cs c)) = b2t c
    have h' : ψ (md 6 (u + gt cs (c + 12))) = b2t (c + 12) := h
    rw [gt12, b2t12] at h'; exact h'
  | d :: ds, u, c, h => ⟨sat_c12 cs ψ ds u c h.1,
      sat_c12 cs ψ ds (u + d) (c + 1) (by rw [show c + 1 + 12 = c + 12 + 1 by lib_nat]; exact h.2)⟩

theorem okE (P : Nat → Prop) (v : Nat) : OkB P v e6 :=
  ⟨fun e => Bool.noConfusion e, fun e => Bool.noConfusion e, fun e => Bool.noConfusion e, fun e => Bool.noConfusion e,
   fun e => Bool.noConfusion e, fun e => Bool.noConfusion e⟩

theorem blk_step (cs : Nat) (ψ : Nat → Bool) (d : Nat) (ds : List Nat) (v c cp : Nat)
    (hc : ∀ u, Sat2 cs ψ ds u (cp + 1) → Sat2 cs ψ ds u c) (b b' : B6) (h : OkB (fun u => Sat2 cs ψ (d :: ds) u c) v b)
    (h' : OkB (fun u => Sat2 cs ψ (d :: ds) u cp) v b') :
    OkB (fun u => Sat2 cs ψ ds u c) v (orB b (rotN d b')) :=
  okB_or (okB_mono (fun _ q => q.1) h)
    (okB_rotN (fun u q => sat_v6 cs ψ ds u c q) d v b' (okB_add (okB_mono (fun _ q => hc _ q.2) h')))

def Inv (cs : Nat) (ψ : Nat → Bool) (ds : List Nat) (v c : Nat) (s : S12) : Prop :=
  OkB (fun u => Sat2 cs ψ ds u c) v s.b0 ∧
  OkB (fun u => Sat2 cs ψ ds u (c + 1)) v s.b1 ∧
  OkB (fun u => Sat2 cs ψ ds u (c + 2)) v s.b2 ∧
  OkB (fun u => Sat2 cs ψ ds u (c + 3)) v s.b3 ∧
  OkB (fun u => Sat2 cs ψ ds u (c + 4)) v s.b4 ∧
  OkB (fun u => Sat2 cs ψ ds u (c + 5)) v s.b5 ∧
  OkB (fun u => Sat2 cs ψ ds u (c + 6)) v s.b6 ∧
  OkB (fun u => Sat2 cs ψ ds u (c + 7)) v s.b7 ∧
  OkB (fun u => Sat2 cs ψ ds u (c + 8)) v s.b8 ∧
  OkB (fun u => Sat2 cs ψ ds u (c + 9)) v s.b9 ∧
  OkB (fun u => Sat2 cs ψ ds u (c + 10)) v s.b10 ∧
  OkB (fun u => Sat2 cs ψ ds u (c + 11)) v s.b11

theorem inv_step (cs : Nat) (ψ : Nat → Bool) (d : Nat) (ds : List Nat) (v c : Nat) (s : S12)
    (h : Inv cs ψ (d :: ds) v c s) : Inv cs ψ ds v c (step s d) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  exact ⟨blk_step cs ψ d ds v c (c + 11) (fun u q => sat_c12 cs ψ ds u c q) _ _ h0 h11,
    blk_step cs ψ d ds v (c + 1) c (fun _ q => q) _ _ h1 h0,
    blk_step cs ψ d ds v (c + 2) (c + 1) (fun _ q => q) _ _ h2 h1,
    blk_step cs ψ d ds v (c + 3) (c + 2) (fun _ q => q) _ _ h3 h2,
    blk_step cs ψ d ds v (c + 4) (c + 3) (fun _ q => q) _ _ h4 h3,
    blk_step cs ψ d ds v (c + 5) (c + 4) (fun _ q => q) _ _ h5 h4,
    blk_step cs ψ d ds v (c + 6) (c + 5) (fun _ q => q) _ _ h6 h5,
    blk_step cs ψ d ds v (c + 7) (c + 6) (fun _ q => q) _ _ h7 h6,
    blk_step cs ψ d ds v (c + 8) (c + 7) (fun _ q => q) _ _ h8 h7,
    blk_step cs ψ d ds v (c + 9) (c + 8) (fun _ q => q) _ _ h9 h8,
    blk_step cs ψ d ds v (c + 10) (c + 9) (fun _ q => q) _ _ h10 h9,
    blk_step cs ψ d ds v (c + 11) (c + 10) (fun _ q => q) _ _ h11 h10⟩

theorem inv0 (cs : Nat) (ψ : Nat → Bool) (ds : List Nat) (v c : Nat) (h : Sat2 cs ψ ds v c) :
    Inv cs ψ ds v c st0 :=
  ⟨⟨fun _ => h, fun e => Bool.noConfusion e, fun e => Bool.noConfusion e, fun e => Bool.noConfusion e,
     fun e => Bool.noConfusion e, fun e => Bool.noConfusion e⟩,
   okE _ _,
   okE _ _,
   okE _ _,
   okE _ _,
   okE _ _,
   okE _ _,
   okE _ _,
   okE _ _,
   okE _ _,
   okE _ _,
   okE _ _⟩

def reachL : S12 → List Nat → S12
  | s, [] => s
  | s, d :: ds => reachL (step s d) ds

theorem inv_reach (cs : Nat) (ψ : Nat → Bool) (v c : Nat) :
    ∀ (ds : List Nat) (s : S12), Inv cs ψ ds v c s → Inv cs ψ [] v c (reachL s ds)
  | [], _, h => h
  | d :: ds, s, h => inv_reach cs ψ v c ds (step s d) (inv_step cs ψ d ds v c s h)

theorem inv_get (cs : Nat) (ψ : Nat → Bool) (ds : List Nat) (v c : Nat) (s : S12) (h : Inv cs ψ ds v c s) :
    ∀ m : Nat, m < 12 → OkB (fun u => Sat2 cs ψ ds u (c + m)) v (getS s m)
  | 0, _ => h.1
  | 1, _ => h.2.1
  | 2, _ => h.2.2.1
  | 3, _ => h.2.2.2.1
  | 4, _ => h.2.2.2.2.1
  | 5, _ => h.2.2.2.2.2.1
  | 6, _ => h.2.2.2.2.2.2.1
  | 7, _ => h.2.2.2.2.2.2.2.1
  | 8, _ => h.2.2.2.2.2.2.2.2.1
  | 9, _ => h.2.2.2.2.2.2.2.2.2.1
  | 10, _ => h.2.2.2.2.2.2.2.2.2.2.1
  | 11, _ => h.2.2.2.2.2.2.2.2.2.2.2
  | m + 12, hm => absurd hm (Nat.not_lt_of_ge (Nat.le_add_left 12 m))

/-- Swapping two adjacent steps keeps Sat2. -/
theorem sat_swap (cs : Nat) (ψ : Nat → Bool) (a b : Nat) (ds : List Nat) (v c : Nat) (h : Sat2 cs ψ (a :: b :: ds) v c) :
    Sat2 cs ψ (b :: a :: ds) v c :=
  ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, by rw [show v + b + a = v + a + b by lib_nat]; exact h.2.2⟩⟩

theorem sat_lift (cs : Nat) (ψ : Nat → Bool) (X Y : List Nat) (hXY : ∀ v c, Sat2 cs ψ X v c → Sat2 cs ψ Y v c)
    (b v c : Nat) (h : Sat2 cs ψ (b :: X) v c) : Sat2 cs ψ (b :: Y) v c :=
  ⟨hXY v c h.1, hXY _ _ h.2⟩

def ins (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: ds => cond (Nat.ble a b) (a :: b :: ds) (b :: ins a ds)

def sortL : List Nat → List Nat
  | [] => []
  | d :: ds => ins d (sortL ds)

theorem sat_ins (cs : Nat) (ψ : Nat → Bool) (a : Nat) : ∀ (ds : List Nat) (v c : Nat), Sat2 cs ψ (a :: ds) v c →
    Sat2 cs ψ (ins a ds) v c
  | [], _, _, h => h
  | b :: ds, v, c, h => by
    unfold ins
    cases Nat.ble a b
    · exact sat_lift cs ψ _ _ (fun v' c' q => sat_ins cs ψ a ds v' c' q) b v c (sat_swap cs ψ a b ds v c h)
    · exact h

theorem sat_sort (cs : Nat) (ψ : Nat → Bool) : ∀ (ds : List Nat) (v c : Nat), Sat2 cs ψ ds v c →
    Sat2 cs ψ (sortL ds) v c
  | [], _, _, h => h
  | d :: ds, v, c, h =>
    sat_ins cs ψ d (sortL ds) v c (sat_lift cs ψ _ _ (fun v' c' q => sat_sort cs ψ ds v' c' q) d v c h)

/-- Nondecreasing, every step at least lo and below 6. -/
def Srt : Nat → List Nat → Prop
  | _, [] => True
  | lo, d :: ds => lo ≤ d ∧ d < 6 ∧ Srt d ds

theorem srt_mono : ∀ (ds : List Nat) (lo lo' : Nat), lo' ≤ lo → Srt lo ds → Srt lo' ds
  | [], _, _, _, _ => trivial
  | _ :: _, _, _, h, hs => ⟨Nat.le_trans h hs.1, hs.2.1, hs.2.2⟩

theorem ble_false {a b : Nat} (h : Nat.ble a b = false) : b ≤ a :=
  Nat.le_of_lt (Nat.gt_of_not_le (fun hab => Bool.noConfusion ((Nat.ble_eq_true_of_le hab).symm.trans h)))

theorem srt_ins (a : Nat) (ha : a < 6) : ∀ (ds : List Nat) (lo : Nat), lo ≤ a → Srt lo ds → Srt lo (ins a ds)
  | [], _, h, _ => ⟨h, ha, trivial⟩
  | b :: ds, lo, h, hs => by
    unfold ins
    cases hb : Nat.ble a b
    · exact ⟨hs.1, hs.2.1, srt_ins a ha ds b (ble_false hb) hs.2.2⟩
    · exact ⟨h, ha, Nat.le_of_ble_eq_true hb, hs.2.1, hs.2.2⟩

theorem srt_sort : ∀ ds : List Nat, AllLt ds → Srt 0 (sortL ds)
  | [], _ => trivial
  | d :: ds, h => srt_ins d h.1 (sortL ds) 0 (Nat.zero_le d) (srt_sort ds h.2)

theorem len_ins (a : Nat) : ∀ ds : List Nat, (ins a ds).length = ds.length + 1
  | [] => rfl
  | b :: ds => by
    unfold ins
    cases Nat.ble a b
    · show (ins a ds).length + 1 = ds.length + 1 + 1; rw [len_ins a ds]
    · rfl

theorem len_sort : ∀ ds : List Nat, (sortL ds).length = ds.length
  | [] => rfl
  | d :: ds => by show (ins d (sortL ds)).length = ds.length + 1; rw [len_ins, len_sort ds]

theorem allD_get (f : Nat → S12 → Bool) (s : S12) : ∀ (m lo d : Nat), allD f s lo m = true → lo ≤ d → d < lo + m →
    f d (step s d) = true
  | 0, _, _, _, h1, h2 => absurd (Nat.lt_of_lt_of_le h2 (Nat.le_refl _)) (Nat.not_lt_of_ge h1)
  | m + 1, lo, d, h, h1, h2 => by
    have q := band_true h
    match Nat.le.dest h1 with
    | ⟨0, e⟩ =>
      have e' : d = lo := e.symm
      rw [e']; exact q.1
    | ⟨k + 1, e⟩ =>
      exact allD_get f s m (lo + 1) d q.2 (Nat.le.intro (k := k) (by rw [← e]; lib_nat))
        (by rw [show lo + 1 + m = lo + (m + 1) by lib_nat]; exact h2)

theorem add_sub_l : ∀ n m : Nat, n + m - n = m
  | 0, m => by rw [Nat.zero_add]; rfl
  | n + 1, m => by rw [Nat.succ_add, Nat.succ_sub_succ]; exact add_sub_l n m

theorem add_sub_le {lo n : Nat} (h : lo ≤ n) : lo + (n - lo) = n :=
  match Nat.le.dest h with
  | ⟨k, e⟩ => by rw [← e, add_sub_l]

theorem allC_reach : ∀ (ds : List Nat) (lo : Nat) (s : S12), Srt lo ds → allC ds.length lo s = true →
    allK (reachL s ds) 12 = true
  | [], _, _, _, h => h
  | d :: ds, lo, s, hs, h => by
    have h6 : lo + (6 - lo) = 6 := add_sub_le (Nat.le_trans hs.1 (Nat.le_of_lt hs.2.1))
    exact allC_reach ds d (step s d) hs.2.2
      (allD_get (allC ds.length) s (6 - lo) lo d h hs.1 (by rw [h6]; exact hs.2.1))

theorem allCS_get (s : S12) (k : Nat) : ∀ (n cs : Nat), allCS s k n = true → cs < n → conf s k cs = true
  | 0, _, _, h => absurd h (Nat.not_succ_le_zero _)
  | n + 1, cs, h, hc => by
    have q := band_true h
    match Nat.le.dest (Nat.le_of_lt_succ hc) with
    | ⟨0, e⟩ => have e' : cs = n := e; rw [e']; exact q.1
    | ⟨j + 1, e⟩ => exact allCS_get s k n cs q.2 (Nat.le.intro (k := j) (by rw [← e]; lib_nat))

theorem allK_get (s : S12) : ∀ (n k : Nat), allK s n = true → k < n → allCS s k 6 = true
  | 0, _, _, h => absurd h (Nat.not_succ_le_zero _)
  | n + 1, k, h, hk => by
    have q := band_true h
    match Nat.le.dest (Nat.le_of_lt_succ hk) with
    | ⟨0, e⟩ => have e' : k = n := e; rw [e']; exact q.1
    | ⟨j + 1, e⟩ => exact allK_get s n k q.2 (Nat.le.intro (k := j) (by rw [← e]; lib_nat))

theorem beq_eq_b {a b : Bool} (h : (a == b) = true) : a = b := by cases a <;> cases b <;> first | rfl | exact Bool.noConfusion h

theorem uni_ok (cs : Nat) (ψ : Nat → Bool) (v c : Nat) (s : S12) (h : Inv cs ψ [] v c s) (β : Bool) :
    ∀ m : Nat, m ≤ 12 → OkB (fun u => ψ (md 6 u) = β) v (uni s (c % 12) cs β m)
  | 0, _ => okE _ v
  | m + 1, hm => by
    show OkB _ v (orB (uni s (c % 12) cs β m) (cond (b2t (c % 12 + m) == β)
      (rotN (gt cs (c % 12 + m)) (getS s m)) e6))
    refine okB_or (uni_ok cs ψ v c s h β m (Nat.le_of_succ_le hm)) ?_
    cases hb : (b2t (c % 12 + m) == β)
    · exact okE _ v
    · show OkB _ v (rotN (gt cs (c % 12 + m)) (getS s m))
      refine okB_rotN (fun u q => by rw [show u + 6 = u + 6 * 1 from rfl, md_add_mul six_pos] at q; exact q) _ v _ ?_
      refine okB_add (okB_mono (fun u q => ?_) (inv_get cs ψ [] v c s h m hm))
      have q' : ψ (md 6 (u + gt cs (c + m))) = b2t (c + m) := q
      rw [gt_red, b2t_red, beq_eq_b hb] at q'
      exact q'

theorem not_tf {x : Bool} (h1 : x = true) (h2 : x = false) : False := Bool.noConfusion (h1.symm.trans h2)

/-- **full1.** Six steps below 6, one full weight-1 gate with threshold cs < 6: no top ψ reading the total mod 6
    agrees with the second count bit (b2t) on all 64 subsets. -/
theorem full1 (cs : Nat) (hcs : cs < 6) (ψ : Nat → Bool) (ds : List Nat) (hl : ds.length = 6) (ha : AllLt ds)
    (v c : Nat) (h : Sat2 cs ψ ds v c) : False := by
  have hs := sat_sort cs ψ ds v c h
  have hr := allC_reach (sortL ds) 0 st0 (srt_sort ds ha) (by rw [len_sort, hl]; exact LibAccFull1Chk.chk6)
  have hi := inv_reach cs ψ v c (sortL ds) st0 (inv0 cs ψ (sortL ds) v c hs)
  have hk : c % 12 < 12 := by rw [LibNatMod.mod_eq_md twelve_pos]; exact LibMod.md_lt twelve_pos c
  have hc := allCS_get _ _ 6 cs (allK_get _ 12 (c % 12) hr hk) hcs
  obtain ⟨u, p, q⟩ := meet_ok (uni_ok cs ψ v c _ hi true 12 (Nat.le_refl 12))
    (uni_ok cs ψ v c _ hi false 12 (Nat.le_refl 12)) hc
  exact not_tf p q

end LibAccFull1Sem

#print axioms LibAccFull1Sem.mod6_12
#print axioms LibAccFull1Sem.mod4_12
#print axioms LibAccFull1Sem.gt12
#print axioms LibAccFull1Sem.b2t12
#print axioms LibAccFull1Sem.mod6_red
#print axioms LibAccFull1Sem.mod4_red
#print axioms LibAccFull1Sem.gt_red
#print axioms LibAccFull1Sem.b2t_red
#print axioms LibAccFull1Sem.sat_v6
#print axioms LibAccFull1Sem.sat_c12
#print axioms LibAccFull1Sem.okE
#print axioms LibAccFull1Sem.blk_step
#print axioms LibAccFull1Sem.inv_step
#print axioms LibAccFull1Sem.inv0
#print axioms LibAccFull1Sem.inv_reach
#print axioms LibAccFull1Sem.inv_get
#print axioms LibAccFull1Sem.sat_swap
#print axioms LibAccFull1Sem.sat_lift
#print axioms LibAccFull1Sem.sat_ins
#print axioms LibAccFull1Sem.sat_sort
#print axioms LibAccFull1Sem.srt_mono
#print axioms LibAccFull1Sem.ble_false
#print axioms LibAccFull1Sem.srt_ins
#print axioms LibAccFull1Sem.srt_sort
#print axioms LibAccFull1Sem.len_ins
#print axioms LibAccFull1Sem.len_sort
#print axioms LibAccFull1Sem.allD_get
#print axioms LibAccFull1Sem.add_sub_l
#print axioms LibAccFull1Sem.add_sub_le
#print axioms LibAccFull1Sem.allC_reach
#print axioms LibAccFull1Sem.allCS_get
#print axioms LibAccFull1Sem.allK_get
#print axioms LibAccFull1Sem.beq_eq_b
#print axioms LibAccFull1Sem.uni_ok
#print axioms LibAccFull1Sem.not_tf
#print axioms LibAccFull1Sem.full1

#print axioms LibAccFull1Sem.four_pos
#print axioms LibAccFull1Sem.twelve_pos
