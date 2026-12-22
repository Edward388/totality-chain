/-
  lib/acc/AccDeg2Ramsey.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 157: an AND of k MOD_6
  gates of degree 2 cannot compute AND_n for large n (deg2_fail). Gate j has value
  gv (a j) (b j) F = Σ_{v ∈ F} a j v + Σ_{v before w in F} b j v w on the chosen (false) list F. Colour each variable by
  the base-6 code of its linear coefficients and each pair by the code of its quadratic coefficients (< 6^k); a
  vertex-colour class (cls_ph), a Ramsey sequence inside it (ramsey_seq, s = 12·6^k) and a label pigeonhole (cls_phG)
  give 12 increasing variables on which every gate is symmetric (code_inj), hence ≡ 0 (gv12). So once
  n ≥ 6^k · B_{6^k}(12·6^k), a 12-element false set is accepted by every gate: the cross-window terms of wall W34
  are removed by Ramsey symmetrisation (the bound is a tower in k, not polynomial).
    filtG, cntG, tk, up, fsts, cnt_splitG, cntS_oneG, sum_filtG, cls_phG, mem_filtG, good_filtG, good_tk, len_tk,
    mem_tk, mem_up, asc_up, len_up, mem_fsts, len_fsts, pairs_fsts, asc_fsts, pairs_mono, deg2_fail
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccDeg2Sym

namespace LibAccDeg2Ramsey
open LibMod LibAccRamsey LibAccDeg2Sym LibAccDavBound

def filtG {α : Type} (key : α → Nat) (c : Nat) : List α → List α
  | [] => []
  | w :: l => match Nat.beq (key w) c with
    | true => w :: filtG key c l
    | false => filtG key c l

def cntG {α : Type} (key : α → Nat) (w : α) (c : Nat) : Nat := match Nat.beq (key w) c with | true => 1 | false => 0

def tk {α : Type} : Nat → List α → List α
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, w :: l => w :: tk n l

def up (a : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => a :: up (a + 1) n

def fsts : List (Nat × Nat) → List Nat
  | [] => []
  | q :: l => q.1 :: fsts l

theorem cnt_splitG {α : Type} (key : α → Nat) (w : α) (l : List α) (c : Nat) :
    (filtG key c (w :: l)).length = cntG key w c + (filtG key c l).length := by
  show (match Nat.beq (key w) c with | true => w :: filtG key c l | false => filtG key c l).length =
    (match Nat.beq (key w) c with | true => 1 | false => 0) + (filtG key c l).length
  match Nat.beq (key w) c with
  | true => exact Nat.add_comm _ 1
  | false => exact (Nat.zero_add _).symm

theorem cntS_oneG {α : Type} (key : α → Nat) (w : α) : ∀ C, key w < C → cntS (cntG key w) C = 1 := by
  intro C h
  have e : ∀ c, cntG key w c = cnt (fun _ => key w) 0 c := fun _ => rfl
  rw [cntS_congr _ _ e C]
  exact (cntS_one (fun _ => key w) 0 C).1 h

theorem sum_filtG {α : Type} (key : α → Nat) (C : Nat) : ∀ R : List α, (∀ w, w ∈ R → key w < C) →
    cntS (fun c => (filtG key c R).length) C = R.length
  | [], _ => (cntS_congr _ (fun _ => 0) (fun _ => rfl) C).trans (cntS_zero C)
  | w :: R, h => by
    rw [cntS_congr _ (fun c => cntG key w c + (filtG key c R).length) (cnt_splitG key w R) C, sum_split,
      cntS_oneG key w C (h w (List.Mem.head _)), sum_filtG key C R (fun u hu => h u (List.Mem.tail _ hu))]
    exact Nat.add_comm 1 R.length

theorem cls_phG {α : Type} (key : α → Nat) (C t : Nat) (hC : 0 < C) (R : List α) (hk : ∀ w, w ∈ R → key w < C)
    (hR : C * t ≤ R.length) : ∃ c, c < C ∧ t ≤ (filtG key c R).length :=
  match find_ge (fun c => (filtG key c R).length) t C with
  | Or.inl h => h
  | Or.inr hn => by
    have h1 := sumS_le (fun c => (filtG key c R).length) t C hn
    rw [sum_filtG key C R hk] at h1
    exact absurd (Nat.le_trans (Nat.add_le_add_right hR C) h1)
      (Nat.not_le_of_gt (Nat.lt_add_of_pos_right hC))

theorem mem_filtG {α : Type} (key : α → Nat) (c : Nat) (w : α) : ∀ R : List α, w ∈ filtG key c R → w ∈ R ∧ key w = c
  | [], h => nomatch h
  | u :: R, h => by
    revert h
    show w ∈ (match Nat.beq (key u) c with | true => u :: filtG key c R | false => filtG key c R) → _
    match hb : Nat.beq (key u) c with
    | true =>
      intro h
      match w, h with
      | _, List.Mem.head _ => exact ⟨List.Mem.head _, LibMod.beq_true hb⟩
      | w, List.Mem.tail _ h' =>
        have r := mem_filtG key c w R h'
        exact ⟨List.Mem.tail _ r.1, r.2⟩
    | false =>
      intro h
      have r := mem_filtG key c w R h
      exact ⟨List.Mem.tail _ r.1, r.2⟩

theorem good_filtG (col : Nat → Nat → Nat) (key : Nat × Nat → Nat) (c : Nat) :
    ∀ l : List (Nat × Nat), Good col l → Good col (filtG key c l)
  | [], _ => trivial
  | q :: l, h => by
    show Good col (match Nat.beq (key q) c with | true => q :: filtG key c l | false => filtG key c l)
    match Nat.beq (key q) c with
    | true => exact ⟨fun r hr => h.1 r (mem_filtG key c r l hr).1, good_filtG col key c l h.2⟩
    | false => exact good_filtG col key c l h.2

theorem mem_tk {α : Type} (w : α) : ∀ (n : Nat) (l : List α), w ∈ tk n l → w ∈ l
  | 0, _, h => nomatch h
  | _ + 1, [], h => nomatch h
  | n + 1, _ :: l, h => match w, h with
    | _, List.Mem.head _ => List.Mem.head _
    | w, List.Mem.tail _ h' => List.Mem.tail _ (mem_tk w n l h')

theorem good_tk (col : Nat → Nat → Nat) : ∀ (n : Nat) (l : List (Nat × Nat)), Good col l → Good col (tk n l)
  | 0, _, _ => trivial
  | _ + 1, [], _ => trivial
  | n + 1, _ :: l, h => ⟨fun r hr => h.1 r (mem_tk r n l hr), good_tk col n l h.2⟩

theorem len_tk {α : Type} : ∀ (n : Nat) (l : List α), n ≤ l.length → (tk n l).length = n
  | 0, _, _ => rfl
  | n + 1, [], h => absurd h (Nat.not_succ_le_zero n)
  | n + 1, _ :: l, h => congrArg (· + 1) (len_tk n l (Nat.le_of_succ_le_succ h))

theorem mem_up (w : Nat) : ∀ (n a : Nat), w ∈ up a n → a ≤ w ∧ w < a + n
  | 0, _, h => nomatch h
  | n + 1, a, h => match w, h with
    | _, List.Mem.head _ => ⟨Nat.le_refl a, Nat.lt_add_of_pos_right (Nat.succ_pos n)⟩
    | w, List.Mem.tail _ h' =>
      have r := mem_up w n (a + 1) h'
      ⟨Nat.le_of_succ_le r.1, by
        have e : a + 1 + n = a + (n + 1) := by lib_nat
        rw [← e]
        exact r.2⟩

theorem asc_up : ∀ (n a : Nat), Asc (up a n)
  | 0, _ => trivial
  | n + 1, a => ⟨fun w hw => (mem_up w n (a + 1) hw).1, asc_up n (a + 1)⟩

theorem len_up : ∀ (n a : Nat), (up a n).length = n
  | 0, _ => rfl
  | n + 1, a => congrArg (· + 1) (len_up n (a + 1))

theorem mem_fsts (v : Nat) : ∀ l : List (Nat × Nat), v ∈ fsts l → ∃ q, q ∈ l ∧ q.1 = v
  | [], h => nomatch h
  | q :: l, h => match v, h with
    | _, List.Mem.head _ => ⟨q, List.Mem.head _, rfl⟩
    | v, List.Mem.tail _ h' => match mem_fsts v l h' with
      | ⟨r, hr, he⟩ => ⟨r, List.Mem.tail _ hr, he⟩

theorem len_fsts : ∀ l : List (Nat × Nat), (fsts l).length = l.length
  | [] => rfl
  | _ :: l => congrArg (· + 1) (len_fsts l)

theorem pairs_fsts (col : Nat → Nat → Nat) (c : Nat) : ∀ l : List (Nat × Nat), Good col l → (∀ q, q ∈ l → q.2 = c) →
    Pairs (fun v w => col v w = c) (fsts l)
  | [], _, _ => trivial
  | q :: l, h, hc => ⟨fun w hw => match mem_fsts w l hw with
      | ⟨r, hr, he⟩ => by
        rw [← he, ← hc q (List.Mem.head _)]
        exact (h.1 r hr).1,
    pairs_fsts col c l h.2 (fun r hr => hc r (List.Mem.tail _ hr))⟩

theorem asc_fsts (col : Nat → Nat → Nat) : ∀ l : List (Nat × Nat), Good col l → Asc (fsts l)
  | [], _ => trivial
  | _ :: l, h => ⟨fun w hw => match mem_fsts w l hw with
      | ⟨r, hr, he⟩ => he ▸ (h.1 r hr).2, asc_fsts col l h.2⟩

theorem pairs_mono (P Q : Nat → Nat → Prop) (hPQ : ∀ v w, P v w → Q v w) : ∀ l : List Nat, Pairs P l → Pairs Q l
  | [], _ => trivial
  | v :: l, h => ⟨fun w hw => hPQ v w (h.1 w hw), pairs_mono P Q hPQ l h.2⟩

/-- **An AND of k degree-2 MOD_6 gates fails AND_n once n ≥ 6^k · B_{6^k}(12·6^k).** -/
theorem deg2_fail (k n : Nat) (a : Nat → Nat → Nat) (b : Nat → Nat → Nat → Nat)
    (hn : 6 ^ k * B (6 ^ k) (6 ^ k * 12) ≤ n) :
    ∃ F : List Nat, F.length = 12 ∧ (∀ v, v ∈ F → v < n) ∧ Asc F ∧
      ∀ j, j < k → md 6 (gv (a j) (b j) F) = 0 := by
  have hC : 0 < 6 ^ k := LibAccMod6Kummer.pw_pos 6 (by decide) k
  let col : Nat → Nat → Nat := fun u w => code 6 (fun j => b j u w) k
  let vc : Nat → Nat := fun v => code 6 (fun j => a j v) k
  have hcol : ∀ u w, col u w < 6 ^ k := fun u w => code_lt 6 (by decide) _ k
  have hvc : ∀ v, vc v < 6 ^ k := fun v => code_lt 6 (by decide) _ k
  obtain ⟨α', _, hα⟩ := cls_ph vc (6 ^ k) (B (6 ^ k) (6 ^ k * 12)) hC (up 0 n) (fun w _ => hvc w)
    (by rw [len_up]; exact hn)
  obtain ⟨seq, hlen, hG, hm⟩ := ramsey_seq col (6 ^ k) hC hcol (6 ^ k * 12) (filt vc α' (up 0 n))
    (asc_filt vc α' _ (asc_up n 0)) hα
  obtain ⟨c, _, hc12⟩ := cls_phG (fun q : Nat × Nat => q.2) (6 ^ k) 12 hC seq (fun q hq => (hm q hq).2)
    (Nat.le_of_eq hlen.symm)
  let S2 := tk 12 (filtG (fun q : Nat × Nat => q.2) c seq)
  have hS2m : ∀ q, q ∈ S2 → q ∈ seq ∧ q.2 = c := fun q hq =>
    mem_filtG (fun q : Nat × Nat => q.2) c q seq (mem_tk q 12 _ hq)
  have hS2G : Good col S2 := good_tk col 12 _ (good_filtG col _ c seq hG)
  have hS2l : S2.length = 12 := len_tk 12 _ hc12
  have hFm : ∀ v, v ∈ fsts S2 → v ∈ filt vc α' (up 0 n) := fun v hv => match mem_fsts v S2 hv with
    | ⟨q, hq, he⟩ => he ▸ (hm q (hS2m q hq).1).1
  have hP := pairs_fsts col c S2 hS2G (fun q hq => (hS2m q hq).2)
  have hl : (fsts S2).length = 12 := (len_fsts S2).trans hS2l
  refine ⟨fsts S2, hl, fun v hv => ?_, asc_fsts col S2 hS2G, fun j hj => ?_⟩
  · have r := mem_up v n 0 (mem_filt vc α' v _ (hFm v hv)).1
    have e : 0 + n = n := Nat.zero_add n
    rw [← e]
    exact r.2
  · match hF : fsts S2, hl, hP with
    | [], hl', _ => exact Nat.noConfusion hl'
    | [_], hl', _ => exact Nat.noConfusion (Nat.succ.inj hl')
    | v0 :: v1 :: rest, hl', hP' =>
      have hv0 : vc v0 = α' := (mem_filt vc α' v0 _ (hFm v0 (by rw [hF]; exact List.Mem.head _))).2
      have hc01 : col v0 v1 = c := hP'.1 v1 (List.Mem.head _)
      apply gv12 (a j) (b j) (a j v0) (b j v0 v1) (v0 :: v1 :: rest) hl'
      · intro v hv
        have hvv : vc v = α' := (mem_filt vc α' v _ (hFm v (by rw [hF]; exact hv))).2
        exact code_inj 6 (by decide) _ _ k (hvv.trans hv0.symm) j hj
      · exact pairs_mono _ _ (fun v w (h : col v w = c) => code_inj 6 (by decide) _ _ k (h.trans hc01.symm) j hj)
          _ hP'

end LibAccDeg2Ramsey

#print axioms LibAccDeg2Ramsey.cnt_splitG
#print axioms LibAccDeg2Ramsey.cntS_oneG
#print axioms LibAccDeg2Ramsey.sum_filtG
#print axioms LibAccDeg2Ramsey.cls_phG
#print axioms LibAccDeg2Ramsey.mem_filtG
#print axioms LibAccDeg2Ramsey.good_filtG
#print axioms LibAccDeg2Ramsey.mem_tk
#print axioms LibAccDeg2Ramsey.good_tk
#print axioms LibAccDeg2Ramsey.len_tk
#print axioms LibAccDeg2Ramsey.mem_up
#print axioms LibAccDeg2Ramsey.asc_up
#print axioms LibAccDeg2Ramsey.len_up
#print axioms LibAccDeg2Ramsey.mem_fsts
#print axioms LibAccDeg2Ramsey.len_fsts
#print axioms LibAccDeg2Ramsey.pairs_fsts
#print axioms LibAccDeg2Ramsey.asc_fsts
#print axioms LibAccDeg2Ramsey.pairs_mono
#print axioms LibAccDeg2Ramsey.deg2_fail
