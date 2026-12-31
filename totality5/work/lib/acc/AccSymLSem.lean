/-
  lib/acc/AccSymLSem.lean — T46 shared library, P vs NP cell 5' (round 1248, semantic part of the symmetric-large-gate case).
  Sat3 H ψ ds v c: for every subset S of the inputs with steps ds, ψ (md 6 (v + sum S + H (c + |S|))) equals the
  second count bit b2t (c + |S|), where H is the contribution of large gates that see only the count of ones.
  symL: if H is 6-periodic, eleven steps below 6 give a contradiction (via AccSymLChk.chk11: two subsets with the
  same sum mod 6 and sizes 6 apart flip the bit while H is unchanged). Same sorting and 12-block invariant as
  AccFull1Sem.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSymLChk
import lib.acc.AccFull1Circ
import lib.acc.AccIndep6Sem
import lib.NatModBridge
namespace LibAccSymLSem
open LibMod (md md_add_mul)
open LibAccIndep6Chk (B6 rotN orB meet e6)
open LibAccFull1Chk (S12 step b2t allD st0 getS)
open LibAccSymLChk (anyJ allJ)
open LibAccIndep6Sem (OkB okB_or okB_mono okB_rotN okB_add or_true_cases band_true meet_ok six_pos AllLt)

/-- All subsets of the inputs with steps ds, from value v (small gates) and count c; the large gates add H c (a
    function of the count); the top reads the total mod 6 and must give the second count bit b2t. -/
def Sat3 (H : Nat → Nat) (ψ : Nat → Bool) : List Nat → Nat → Nat → Prop
  | [], v, c => ψ (md 6 (v + H c)) = b2t c
  | d :: ds, v, c => Sat3 H ψ ds v c ∧ Sat3 H ψ ds (v + d) (c + 1)

theorem four_pos : 0 < 4 := Nat.succ_pos 3
theorem twelve_pos : 0 < 12 := Nat.succ_pos 11

theorem mod6_12 (c : Nat) : (c + 12) % 6 = c % 6 := by
  rw [LibNatMod.mod_eq_md six_pos, LibNatMod.mod_eq_md six_pos]; exact md_add_mul six_pos c 2

theorem mod4_12 (c : Nat) : (c + 12) % 4 = c % 4 := by
  rw [LibNatMod.mod_eq_md four_pos, LibNatMod.mod_eq_md four_pos]; exact md_add_mul four_pos c 3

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

theorem b2t_red (c m : Nat) : b2t (c + m) = b2t (c % 12 + m) := by unfold b2t; rw [mod4_red]

theorem sat_v6 (H : Nat → Nat) (ψ : Nat → Bool) : ∀ (ds : List Nat) (u c : Nat), Sat3 H ψ ds (u + 6) c → Sat3 H ψ ds u c
  | [], u, c, h => by
    show ψ (md 6 (u + H c)) = b2t c
    have h' : ψ (md 6 (u + 6 + H c)) = b2t c := h
    rw [show u + 6 + H c = (u + H c) + 6 * 1 by lib_nat, md_add_mul six_pos] at h'; exact h'
  | d :: ds, u, c, h => ⟨sat_v6 H ψ ds u c h.1,
      sat_v6 H ψ ds (u + d) (c + 1) (by rw [show u + d + 6 = u + 6 + d by lib_nat]; exact h.2)⟩

theorem sat_c12 (H : Nat → Nat) (hH : ∀ c, H (c + 12) = H c) (ψ : Nat → Bool) : ∀ (ds : List Nat) (u c : Nat), Sat3 H ψ ds u (c + 12) →
    Sat3 H ψ ds u c
  | [], u, c, h => by
    show ψ (md 6 (u + H c)) = b2t c
    have h' : ψ (md 6 (u + H (c + 12))) = b2t (c + 12) := h
    rw [hH, b2t12] at h'; exact h'
  | d :: ds, u, c, h => ⟨sat_c12 H hH ψ ds u c h.1,
      sat_c12 H hH ψ ds (u + d) (c + 1) (by rw [show c + 1 + 12 = c + 12 + 1 by lib_nat]; exact h.2)⟩

theorem okE (P : Nat → Prop) (v : Nat) : OkB P v e6 :=
  ⟨fun e => Bool.noConfusion e, fun e => Bool.noConfusion e, fun e => Bool.noConfusion e, fun e => Bool.noConfusion e,
   fun e => Bool.noConfusion e, fun e => Bool.noConfusion e⟩

theorem blk_step (H : Nat → Nat) (ψ : Nat → Bool) (d : Nat) (ds : List Nat) (v c cp : Nat)
    (hc : ∀ u, Sat3 H ψ ds u (cp + 1) → Sat3 H ψ ds u c) (b b' : B6) (h : OkB (fun u => Sat3 H ψ (d :: ds) u c) v b)
    (h' : OkB (fun u => Sat3 H ψ (d :: ds) u cp) v b') :
    OkB (fun u => Sat3 H ψ ds u c) v (orB b (rotN d b')) :=
  okB_or (okB_mono (fun _ q => q.1) h)
    (okB_rotN (fun u q => sat_v6 H ψ ds u c q) d v b' (okB_add (okB_mono (fun _ q => hc _ q.2) h')))

def Inv (H : Nat → Nat) (ψ : Nat → Bool) (ds : List Nat) (v c : Nat) (s : S12) : Prop :=
  OkB (fun u => Sat3 H ψ ds u c) v s.b0 ∧
  OkB (fun u => Sat3 H ψ ds u (c + 1)) v s.b1 ∧
  OkB (fun u => Sat3 H ψ ds u (c + 2)) v s.b2 ∧
  OkB (fun u => Sat3 H ψ ds u (c + 3)) v s.b3 ∧
  OkB (fun u => Sat3 H ψ ds u (c + 4)) v s.b4 ∧
  OkB (fun u => Sat3 H ψ ds u (c + 5)) v s.b5 ∧
  OkB (fun u => Sat3 H ψ ds u (c + 6)) v s.b6 ∧
  OkB (fun u => Sat3 H ψ ds u (c + 7)) v s.b7 ∧
  OkB (fun u => Sat3 H ψ ds u (c + 8)) v s.b8 ∧
  OkB (fun u => Sat3 H ψ ds u (c + 9)) v s.b9 ∧
  OkB (fun u => Sat3 H ψ ds u (c + 10)) v s.b10 ∧
  OkB (fun u => Sat3 H ψ ds u (c + 11)) v s.b11

theorem inv_step (H : Nat → Nat) (hH : ∀ c, H (c + 12) = H c) (ψ : Nat → Bool) (d : Nat) (ds : List Nat) (v c : Nat) (s : S12)
    (h : Inv H ψ (d :: ds) v c s) : Inv H ψ ds v c (step s d) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  exact ⟨blk_step H ψ d ds v c (c + 11) (fun u q => sat_c12 H hH ψ ds u c q) _ _ h0 h11,
    blk_step H ψ d ds v (c + 1) c (fun _ q => q) _ _ h1 h0,
    blk_step H ψ d ds v (c + 2) (c + 1) (fun _ q => q) _ _ h2 h1,
    blk_step H ψ d ds v (c + 3) (c + 2) (fun _ q => q) _ _ h3 h2,
    blk_step H ψ d ds v (c + 4) (c + 3) (fun _ q => q) _ _ h4 h3,
    blk_step H ψ d ds v (c + 5) (c + 4) (fun _ q => q) _ _ h5 h4,
    blk_step H ψ d ds v (c + 6) (c + 5) (fun _ q => q) _ _ h6 h5,
    blk_step H ψ d ds v (c + 7) (c + 6) (fun _ q => q) _ _ h7 h6,
    blk_step H ψ d ds v (c + 8) (c + 7) (fun _ q => q) _ _ h8 h7,
    blk_step H ψ d ds v (c + 9) (c + 8) (fun _ q => q) _ _ h9 h8,
    blk_step H ψ d ds v (c + 10) (c + 9) (fun _ q => q) _ _ h10 h9,
    blk_step H ψ d ds v (c + 11) (c + 10) (fun _ q => q) _ _ h11 h10⟩

theorem inv0 (H : Nat → Nat) (ψ : Nat → Bool) (ds : List Nat) (v c : Nat) (h : Sat3 H ψ ds v c) :
    Inv H ψ ds v c st0 :=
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

theorem inv_reach (H : Nat → Nat) (hH : ∀ c, H (c + 12) = H c) (ψ : Nat → Bool) (v c : Nat) :
    ∀ (ds : List Nat) (s : S12), Inv H ψ ds v c s → Inv H ψ [] v c (reachL s ds)
  | [], _, h => h
  | d :: ds, s, h => inv_reach H hH ψ v c ds (step s d) (inv_step H hH ψ d ds v c s h)

theorem inv_get (H : Nat → Nat) (ψ : Nat → Bool) (ds : List Nat) (v c : Nat) (s : S12) (h : Inv H ψ ds v c s) :
    ∀ m : Nat, m < 12 → OkB (fun u => Sat3 H ψ ds u (c + m)) v (getS s m)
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
theorem sat_swap (H : Nat → Nat) (ψ : Nat → Bool) (a b : Nat) (ds : List Nat) (v c : Nat) (h : Sat3 H ψ (a :: b :: ds) v c) :
    Sat3 H ψ (b :: a :: ds) v c :=
  ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, by rw [show v + b + a = v + a + b by lib_nat]; exact h.2.2⟩⟩

theorem sat_lift (H : Nat → Nat) (ψ : Nat → Bool) (X Y : List Nat) (hXY : ∀ v c, Sat3 H ψ X v c → Sat3 H ψ Y v c)
    (b v c : Nat) (h : Sat3 H ψ (b :: X) v c) : Sat3 H ψ (b :: Y) v c :=
  ⟨hXY v c h.1, hXY _ _ h.2⟩

def ins (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: ds => cond (Nat.ble a b) (a :: b :: ds) (b :: ins a ds)

def sortL : List Nat → List Nat
  | [] => []
  | d :: ds => ins d (sortL ds)

theorem sat_ins (H : Nat → Nat) (ψ : Nat → Bool) (a : Nat) : ∀ (ds : List Nat) (v c : Nat), Sat3 H ψ (a :: ds) v c →
    Sat3 H ψ (ins a ds) v c
  | [], _, _, h => h
  | b :: ds, v, c, h => by
    unfold ins
    cases Nat.ble a b
    · exact sat_lift H ψ _ _ (fun v' c' q => sat_ins H ψ a ds v' c' q) b v c (sat_swap H ψ a b ds v c h)
    · exact h

theorem sat_sort (H : Nat → Nat) (ψ : Nat → Bool) : ∀ (ds : List Nat) (v c : Nat), Sat3 H ψ ds v c →
    Sat3 H ψ (sortL ds) v c
  | [], _, _, h => h
  | d :: ds, v, c, h =>
    sat_ins H ψ d (sortL ds) v c (sat_lift H ψ _ _ (fun v' c' q => sat_sort H ψ ds v' c' q) d v c h)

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

theorem allJ_reach : ∀ (ds : List Nat) (lo : Nat) (s : S12), Srt lo ds → allJ ds.length lo s = true →
    anyJ (reachL s ds) = true
  | [], _, _, _, h => h
  | d :: ds, lo, s, hs, h => by
    have h6 : lo + (6 - lo) = 6 := add_sub_le (Nat.le_trans hs.1 (Nat.le_of_lt hs.2.1))
    exact allJ_reach ds d (step s d) hs.2.2
      (allD_get (allJ ds.length) s (6 - lo) lo d h hs.1 (by rw [h6]; exact hs.2.1))

theorem b2t6 (r : Nat) : b2t (r + 6) = !b2t r := by
  rw [← LibAccFull1Circ.pb, ← LibAccFull1Circ.pb, show r + 6 = r + 4 + 2 from rfl, LibAccTwoStep.par_ch2_two,
    LibAccFull1Circ.pb, LibAccFull1Circ.b2t4, LibAccFull1Circ.pb]

theorem not_tf {x : Bool} (h1 : x = true) (h2 : x = false) : False := Bool.noConfusion (h1.symm.trans h2)

theorem pair6 (H : Nat → Nat) (hH : ∀ c, H (c + 6) = H c) (ψ : Nat → Bool) (v c j : Nat) (b b' : B6)
    (h : OkB (fun u => Sat3 H ψ [] u (c + j)) v b) (h' : OkB (fun u => Sat3 H ψ [] u (c + (j + 6))) v b')
    (hm : meet b b' = true) : False := by
  obtain ⟨u, p, q⟩ := meet_ok h h' hm
  have p' : ψ (md 6 (u + H (c + j))) = b2t (c + j) := p
  have q' : ψ (md 6 (u + H (c + (j + 6)))) = b2t (c + (j + 6)) := q
  rw [show c + (j + 6) = c + j + 6 from rfl, hH, b2t6, ← p'] at q'
  cases hx : ψ (md 6 (u + H (c + j))) <;> rw [hx] at q' <;> exact Bool.noConfusion q'

theorem or_cases6 {a b c d e f : Bool} (h : (a || b || c || d || e || f) = true) :
    a = true ∨ b = true ∨ c = true ∨ d = true ∨ e = true ∨ f = true :=
  match or_true_cases h with
  | Or.inr hf => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hf))))
  | Or.inl h =>
    match or_true_cases h with
    | Or.inr he => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he))))
    | Or.inl h =>
      match or_true_cases h with
      | Or.inr hd => Or.inr (Or.inr (Or.inr (Or.inl hd)))
      | Or.inl h =>
        match or_true_cases h with
        | Or.inr hc => Or.inr (Or.inr (Or.inl hc))
        | Or.inl h =>
          match or_true_cases h with
          | Or.inr hb => Or.inr (Or.inl hb)
          | Or.inl ha => Or.inl ha

/-- **symL.** Eleven steps below 6 and large gates adding H (count) with H 6-periodic: no top ψ reading the total
    mod 6 agrees with the second count bit on all 2^11 subsets. -/
theorem symL (H : Nat → Nat) (hH : ∀ c, H (c + 6) = H c) (ψ : Nat → Bool) (ds : List Nat) (hl : ds.length = 11)
    (ha : AllLt ds) (v c : Nat) (h : Sat3 H ψ ds v c) : False := by
  have hH12 : ∀ c, H (c + 12) = H c := fun c => by rw [show c + 12 = c + 6 + 6 from rfl, hH, hH]
  have hs := sat_sort H ψ ds v c h
  have hr := allJ_reach (sortL ds) 0 st0 (srt_sort ds ha) (by rw [len_sort, hl]; exact LibAccSymLChk.chk11)
  have hi := inv_reach H hH12 ψ v c (sortL ds) st0 (inv0 H ψ (sortL ds) v c hs)
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hi
  unfold anyJ at hr
  rcases or_cases6 hr with e | e | e | e | e | e
  · exact pair6 H hH ψ v c 0 _ _ h0 h6 e
  · exact pair6 H hH ψ v c 1 _ _ h1 h7 e
  · exact pair6 H hH ψ v c 2 _ _ h2 h8 e
  · exact pair6 H hH ψ v c 3 _ _ h3 h9 e
  · exact pair6 H hH ψ v c 4 _ _ h4 h10 e
  · exact pair6 H hH ψ v c 5 _ _ h5 h11 e

end LibAccSymLSem

#print axioms LibAccSymLSem.four_pos
#print axioms LibAccSymLSem.twelve_pos
#print axioms LibAccSymLSem.mod6_12
#print axioms LibAccSymLSem.mod4_12
#print axioms LibAccSymLSem.b2t12
#print axioms LibAccSymLSem.mod6_red
#print axioms LibAccSymLSem.mod4_red
#print axioms LibAccSymLSem.b2t_red
#print axioms LibAccSymLSem.sat_v6
#print axioms LibAccSymLSem.sat_c12
#print axioms LibAccSymLSem.okE
#print axioms LibAccSymLSem.blk_step
#print axioms LibAccSymLSem.inv_step
#print axioms LibAccSymLSem.inv0
#print axioms LibAccSymLSem.inv_reach
#print axioms LibAccSymLSem.inv_get
#print axioms LibAccSymLSem.sat_swap
#print axioms LibAccSymLSem.sat_lift
#print axioms LibAccSymLSem.sat_ins
#print axioms LibAccSymLSem.sat_sort
#print axioms LibAccSymLSem.srt_mono
#print axioms LibAccSymLSem.ble_false
#print axioms LibAccSymLSem.srt_ins
#print axioms LibAccSymLSem.srt_sort
#print axioms LibAccSymLSem.len_ins
#print axioms LibAccSymLSem.len_sort
#print axioms LibAccSymLSem.allD_get
#print axioms LibAccSymLSem.add_sub_l
#print axioms LibAccSymLSem.add_sub_le
#print axioms LibAccSymLSem.allJ_reach
#print axioms LibAccSymLSem.b2t6
#print axioms LibAccSymLSem.not_tf
#print axioms LibAccSymLSem.pair6
#print axioms LibAccSymLSem.or_cases6
#print axioms LibAccSymLSem.symL
