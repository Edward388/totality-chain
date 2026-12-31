/-
  lib/acc/AccIndep6Sem.lean — T46 shared library, P vs NP cell 5' (round 1237, semantic part of AccIndep6).
  Sat ψ bb ds v c: for every subset S of the inputs with steps ds, ψ (md 6 (v + sum of S)) = bb (c + |S|).
  indep6: six steps below 6 and any target bb with bb (c + 2) = !bb c (e.g. the second count bit) give a
  contradiction. The proof tracks an invariant on the reachability states of AccIndep6Chk and uses chk6.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccIndep6Chk
import lib.ModN
namespace LibAccIndep6Sem
open LibMod (md md_add_mul)
open LibAccIndep6Chk

/-- All subsets of the inputs with steps ds, from value v and count c: the top reading the value mod 6 agrees with
    the target bb on the count. -/
def Sat (ψ bb : Nat → Bool) : List Nat → Nat → Nat → Prop
  | [], v, c => ψ (md 6 v) = bb c
  | d :: ds, v, c => Sat ψ bb ds v c ∧ Sat ψ bb ds (v + d) (c + 1)

theorem six_pos : 0 < 6 := Nat.succ_pos 5

theorem md6_add6 (u : Nat) : md 6 (u + 6) = md 6 u := md_add_mul six_pos u 1

theorem sat_v6 (ψ bb : Nat → Bool) : ∀ (ds : List Nat) (u c : Nat), Sat ψ bb ds (u + 6) c → Sat ψ bb ds u c
  | [], u, c, h => by
    show ψ (md 6 u) = bb c
    have h' : ψ (md 6 (u + 6)) = bb c := h
    rw [md6_add6] at h'; exact h'
  | d :: ds, u, c, h => ⟨sat_v6 ψ bb ds u c h.1,
      sat_v6 ψ bb ds (u + d) (c + 1) (by rw [show u + d + 6 = u + 6 + d by lib_nat]; exact h.2)⟩

theorem sat_c4 (ψ bb : Nat → Bool) (hb : ∀ c, bb (c + 2) = !bb c) :
    ∀ (ds : List Nat) (u c : Nat), Sat ψ bb ds u (c + 4) → Sat ψ bb ds u c
  | [], u, c, h => by
    show ψ (md 6 u) = bb c
    have h' : ψ (md 6 u) = bb (c + 4) := h
    rw [show c + 4 = c + 2 + 2 from rfl, hb, hb, Bool.not_not] at h'; exact h'
  | d :: ds, u, c, h => ⟨sat_c4 ψ bb hb ds u c h.1,
      sat_c4 ψ bb hb ds (u + d) (c + 1) (by rw [show c + 1 + 4 = c + 4 + 1 by lib_nat]; exact h.2)⟩

/-- Every element w of the subset b satisfies P (v + w). -/
def OkB (P : Nat → Prop) (v : Nat) (b : B6) : Prop :=
  (b.a0 = true → P (v + 0)) ∧ (b.a1 = true → P (v + 1)) ∧ (b.a2 = true → P (v + 2)) ∧
  (b.a3 = true → P (v + 3)) ∧ (b.a4 = true → P (v + 4)) ∧ (b.a5 = true → P (v + 5))

theorem or_true_cases {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a
  · exact Or.inr h
  · exact Or.inl rfl

theorem okB_or {P : Nat → Prop} {v : Nat} {b b' : B6} (h : OkB P v b) (h' : OkB P v b') : OkB P v (orB b b') :=
  ⟨fun e => (or_true_cases e).elim h.1 h'.1, fun e => (or_true_cases e).elim h.2.1 h'.2.1,
   fun e => (or_true_cases e).elim h.2.2.1 h'.2.2.1, fun e => (or_true_cases e).elim h.2.2.2.1 h'.2.2.2.1,
   fun e => (or_true_cases e).elim h.2.2.2.2.1 h'.2.2.2.2.1,
   fun e => (or_true_cases e).elim h.2.2.2.2.2 h'.2.2.2.2.2⟩

theorem okB_mono {P Q : Nat → Prop} (hPQ : ∀ u, P u → Q u) {v : Nat} {b : B6} (h : OkB P v b) : OkB Q v b :=
  ⟨fun e => hPQ _ (h.1 e), fun e => hPQ _ (h.2.1 e), fun e => hPQ _ (h.2.2.1 e), fun e => hPQ _ (h.2.2.2.1 e),
   fun e => hPQ _ (h.2.2.2.2.1 e), fun e => hPQ _ (h.2.2.2.2.2 e)⟩

theorem okB_rot1 {P : Nat → Prop} (hP : ∀ u, P (u + 6) → P u) {v : Nat} {b : B6} (h : OkB P (v + 1) b) :
    OkB P v (rot1 b) :=
  ⟨fun e => hP _ (by rw [show v + 0 + 6 = v + 1 + 5 by lib_nat]; exact h.2.2.2.2.2 e),
   fun e => h.1 e, fun e => h.2.1 e, fun e => h.2.2.1 e, fun e => h.2.2.2.1 e, fun e => h.2.2.2.2.1 e⟩

theorem okB_rotN {P : Nat → Prop} (hP : ∀ u, P (u + 6) → P u) : ∀ (d v : Nat) (b : B6), OkB P (v + d) b →
    OkB P v (rotN d b)
  | 0, _, _, h => h
  | d + 1, v, b, h => okB_rot1 hP (okB_rotN hP d (v + 1) b (by rw [show v + 1 + d = v + (d + 1) by lib_nat]; exact h))

theorem okB_add {P : Nat → Prop} {v d : Nat} {b : B6} (h : OkB (fun u => P (u + d)) v b) : OkB P (v + d) b :=
  ⟨fun e => by rw [show v + d + 0 = v + 0 + d by lib_nat]; exact h.1 e,
   fun e => by rw [show v + d + 1 = v + 1 + d by lib_nat]; exact h.2.1 e,
   fun e => by rw [show v + d + 2 = v + 2 + d by lib_nat]; exact h.2.2.1 e,
   fun e => by rw [show v + d + 3 = v + 3 + d by lib_nat]; exact h.2.2.2.1 e,
   fun e => by rw [show v + d + 4 = v + 4 + d by lib_nat]; exact h.2.2.2.2.1 e,
   fun e => by rw [show v + d + 5 = v + 5 + d by lib_nat]; exact h.2.2.2.2.2 e⟩

/-- The state invariant: block j holds only values w with Sat ds (v + w) (c + j). -/
def Inv (ψ bb : Nat → Bool) (ds : List Nat) (v c : Nat) (s : St) : Prop :=
  OkB (fun u => Sat ψ bb ds u c) v s.c0 ∧ OkB (fun u => Sat ψ bb ds u (c + 1)) v s.c1 ∧
  OkB (fun u => Sat ψ bb ds u (c + 2)) v s.c2 ∧ OkB (fun u => Sat ψ bb ds u (c + 3)) v s.c3

/-- One block of a step: old values plus the rotated previous block. -/
theorem blk_step (ψ bb : Nat → Bool) (d : Nat) (ds : List Nat) (v c cp : Nat)
    (hc : ∀ u, Sat ψ bb ds u (cp + 1) → Sat ψ bb ds u c) (b b' : B6) (h : OkB (fun u => Sat ψ bb (d :: ds) u c) v b)
    (h' : OkB (fun u => Sat ψ bb (d :: ds) u cp) v b') :
    OkB (fun u => Sat ψ bb ds u c) v (orB b (rotN d b')) :=
  okB_or (okB_mono (fun _ q => q.1) h)
    (okB_rotN (fun u q => sat_v6 ψ bb ds u c q) d v b' (okB_add (okB_mono (fun _ q => hc _ q.2) h')))

theorem inv_step (ψ bb : Nat → Bool) (hb : ∀ c, bb (c + 2) = !bb c) (d : Nat) (ds : List Nat) (v c : Nat) (s : St)
    (h : Inv ψ bb (d :: ds) v c s) : Inv ψ bb ds v c (step s d) :=
  ⟨blk_step ψ bb d ds v c (c + 3) (fun u q => sat_c4 ψ bb hb ds u c q) s.c0 s.c3 h.1 h.2.2.2,
   blk_step ψ bb d ds v (c + 1) c (fun _ q => q) s.c1 s.c0 h.2.1 h.1,
   blk_step ψ bb d ds v (c + 2) (c + 1) (fun _ q => q) s.c2 s.c1 h.2.2.1 h.2.1,
   blk_step ψ bb d ds v (c + 3) (c + 2) (fun _ q => q) s.c3 s.c2 h.2.2.2 h.2.2.1⟩

/-- Process the steps left to right. -/
def reachL : St → List Nat → St
  | s, [] => s
  | s, d :: ds => reachL (step s d) ds

theorem inv_reach (ψ bb : Nat → Bool) (hb : ∀ c, bb (c + 2) = !bb c) (v c : Nat) :
    ∀ (ds : List Nat) (s : St), Inv ψ bb ds v c s → Inv ψ bb [] v c (reachL s ds)
  | [], _, h => h
  | d :: ds, s, h => inv_reach ψ bb hb v c ds (step s d) (inv_step ψ bb hb d ds v c s h)

theorem inv0 (ψ bb : Nat → Bool) (ds : List Nat) (v c : Nat) (h : Sat ψ bb ds v c) : Inv ψ bb ds v c st0 :=
  ⟨⟨fun _ => h, fun e => Bool.noConfusion e, fun e => Bool.noConfusion e, fun e => Bool.noConfusion e,
     fun e => Bool.noConfusion e, fun e => Bool.noConfusion e⟩,
   ⟨fun e => Bool.noConfusion e, fun e => Bool.noConfusion e, fun e => Bool.noConfusion e, fun e => Bool.noConfusion e,
     fun e => Bool.noConfusion e, fun e => Bool.noConfusion e⟩,
   ⟨fun e => Bool.noConfusion e, fun e => Bool.noConfusion e, fun e => Bool.noConfusion e, fun e => Bool.noConfusion e,
     fun e => Bool.noConfusion e, fun e => Bool.noConfusion e⟩,
   ⟨fun e => Bool.noConfusion e, fun e => Bool.noConfusion e, fun e => Bool.noConfusion e, fun e => Bool.noConfusion e,
     fun e => Bool.noConfusion e, fun e => Bool.noConfusion e⟩⟩

theorem band_true {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a
  · exact Bool.noConfusion h
  · exact ⟨rfl, h⟩

/-- Every step is below 6. -/
def AllLt : List Nat → Prop
  | [] => True
  | d :: ds => d < 6 ∧ AllLt ds

theorem allC_step (n : Nat) (s : St) (h : allC (n + 1) s = true) (d : Nat) (hd : d < 6) : allC n (step s d) = true :=
  match d, hd with
  | 0, _ => (band_true (band_true (band_true (band_true (band_true h).1).1).1).1).1
  | 1, _ => (band_true (band_true (band_true (band_true (band_true h).1).1).1).1).2
  | 2, _ => (band_true (band_true (band_true (band_true h).1).1).1).2
  | 3, _ => (band_true (band_true (band_true h).1).1).2
  | 4, _ => (band_true (band_true h).1).2
  | 5, _ => (band_true h).2
  | d + 6, hd => absurd hd (Nat.not_lt_of_ge (Nat.le_add_left 6 d))

theorem allC_reach : ∀ (ds : List Nat) (s : St), AllLt ds → allC ds.length s = true → allC 0 (reachL s ds) = true
  | [], _, _, h => h
  | d :: ds, s, ha, h => allC_reach ds (step s d) ha.2 (allC_step ds.length s h d ha.1)

theorem meet_ok {P Q : Nat → Prop} {v : Nat} {b b' : B6} (h : OkB P v b) (h' : OkB Q v b') (hm : meet b b' = true) :
    ∃ u, P u ∧ Q u := by
  unfold meet at hm
  cases or_true_cases hm with
  | inr e => exact ⟨_, h.2.2.2.2.2 (band_true e).1, h'.2.2.2.2.2 (band_true e).2⟩
  | inl hm =>
  cases or_true_cases hm with
  | inr e => exact ⟨_, h.2.2.2.2.1 (band_true e).1, h'.2.2.2.2.1 (band_true e).2⟩
  | inl hm =>
  cases or_true_cases hm with
  | inr e => exact ⟨_, h.2.2.2.1 (band_true e).1, h'.2.2.2.1 (band_true e).2⟩
  | inl hm =>
  cases or_true_cases hm with
  | inr e => exact ⟨_, h.2.2.1 (band_true e).1, h'.2.2.1 (band_true e).2⟩
  | inl hm =>
  cases or_true_cases hm with
  | inr e => exact ⟨_, h.2.1 (band_true e).1, h'.2.1 (band_true e).2⟩
  | inl e => exact ⟨_, h.1 (band_true e).1, h'.1 (band_true e).2⟩

theorem okB_val {ψ : Nat → Bool} {bb : Nat → Bool} {v c : Nat} {β : Bool} (hc : bb c = β) {b : B6}
    (h : OkB (fun u => Sat ψ bb [] u c) v b) : OkB (fun u => ψ (md 6 u) = β) v b :=
  okB_mono (fun u q => by have q' : ψ (md 6 u) = bb c := q; rw [q', hc]) h

theorem not_self {β : Bool} {x : Bool} (h1 : x = β) (h2 : x = !β) : False := by
  rw [h1] at h2; cases β <;> exact Bool.noConfusion h2

theorem final (ψ bb : Nat → Bool) (hb : ∀ c, bb (c + 2) = !bb c) (v c : Nat) (s : St) (h : Inv ψ bb [] v c s)
    (h0 : conf0 s = true) (h1 : conf1 s = true) : False := by
  have e2 : bb (c + 2) = !bb c := hb c
  have e3 : bb (c + 3) = !bb (c + 1) := hb (c + 1)
  cases ha : bb c <;> cases hb1 : bb (c + 1)
  · -- equal (false, false): conf0
    rw [ha] at e2; rw [hb1] at e3
    obtain ⟨u, p, q⟩ := meet_ok (okB_or (okB_val e2 h.2.2.1) (okB_val e3 h.2.2.2))
      (okB_or (okB_val ha h.1) (okB_val hb1 h.2.1)) h0
    exact not_self q p
  · rw [ha] at e2; rw [hb1] at e3
    obtain ⟨u, p, q⟩ := meet_ok (okB_or (okB_val hb1 h.2.1) (okB_val e2 h.2.2.1))
      (okB_or (okB_val e3 h.2.2.2) (okB_val ha h.1)) h1
    exact not_self q p
  · rw [ha] at e2; rw [hb1] at e3
    obtain ⟨u, p, q⟩ := meet_ok (okB_or (okB_val hb1 h.2.1) (okB_val e2 h.2.2.1))
      (okB_or (okB_val e3 h.2.2.2) (okB_val ha h.1)) h1
    exact not_self p q
  · rw [ha] at e2; rw [hb1] at e3
    obtain ⟨u, p, q⟩ := meet_ok (okB_or (okB_val e2 h.2.2.1) (okB_val e3 h.2.2.2))
      (okB_or (okB_val ha h.1) (okB_val hb1 h.2.1)) h0
    exact not_self p q

/-- **indep6.** Six steps d_i < 6 from value v and count c: no top ψ reading the value mod 6 can agree with a target
    bb satisfying bb (c + 2) = !bb c on all 64 subsets. -/
theorem indep6 (ψ bb : Nat → Bool) (hb : ∀ c, bb (c + 2) = !bb c) (ds : List Nat) (hl : ds.length = 6)
    (ha : AllLt ds) (v c : Nat) (h : Sat ψ bb ds v c) : False := by
  have hr := allC_reach ds st0 ha (by rw [hl]; exact chk6)
  have hi := inv_reach ψ bb hb v c ds st0 (inv0 ψ bb ds v c h)
  have q := band_true hr
  exact final ψ bb hb v c _ hi (band_true (band_true q.1).1).1 (band_true (band_true q.1).1).2

end LibAccIndep6Sem

#print axioms LibAccIndep6Sem.sat_v6
#print axioms LibAccIndep6Sem.sat_c4
#print axioms LibAccIndep6Sem.okB_or
#print axioms LibAccIndep6Sem.okB_mono
#print axioms LibAccIndep6Sem.okB_rot1
#print axioms LibAccIndep6Sem.okB_rotN
#print axioms LibAccIndep6Sem.okB_add
#print axioms LibAccIndep6Sem.blk_step
#print axioms LibAccIndep6Sem.inv_step
#print axioms LibAccIndep6Sem.inv_reach
#print axioms LibAccIndep6Sem.inv0
#print axioms LibAccIndep6Sem.band_true
#print axioms LibAccIndep6Sem.allC_step
#print axioms LibAccIndep6Sem.allC_reach
#print axioms LibAccIndep6Sem.meet_ok
#print axioms LibAccIndep6Sem.okB_val
#print axioms LibAccIndep6Sem.not_self
#print axioms LibAccIndep6Sem.final
#print axioms LibAccIndep6Sem.indep6
#print axioms LibAccIndep6Sem.md6_add6
#print axioms LibAccIndep6Sem.six_pos
#print axioms LibAccIndep6Sem.or_true_cases
