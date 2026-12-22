/-
  lib/acc/AccTBStack.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 203 (wall W34a, the
  Tardos–Barrington route, step B): stacking blocks on which a function of cube degree d is even. Blocks are named
  0, 1, …, i − 1 (Bf j) and lie in the consumed prefix Pre of the ground list G = Pre ++ V; the invariant Inv says
  that every union of blocks is a sublist of Pre on which P is even, and every block is nonempty. One step (step)
  takes the next segment R of V of length 2^i·d + 1 and applies the Chevalley–Warning system lemma
  (lib/acc/AccCWSys.cz) to the 2^i functions Y ↦ P (W ++ Y), W a union of earlier blocks, to get a new nonempty block
  C ⊆ R; k steps need need d k i elements (stack).
    upd, beq_lt, beq_self, upd_self, upd_lt, un_upd, app_nil, un_snoc, up_snoc, subl_pre, subl_app2, lenpw, len_mapF,
    mem_mapF, mem_mapF_inv, dp, tk_dp, Inv, step, need, cancel, stack, inv0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccCWSys
import lib.acc.AccDegDFail

namespace LibAccTBStack
open LibMod LibAccSubs LibAccDegDSym LibAccCube2 LibAccCubeDeg LibAccCubeProj LibAccCWSys LibAccRamseyEH
open LibAccRamseyD LibAccDeg2Ramsey LibAccDegDFail

def upd (Bf : Nat → List Nat) (i : Nat) (C : List Nat) : Nat → List Nat := fun j =>
  match Nat.beq j i with
  | true => C
  | false => Bf j

theorem beq_lt {j i : Nat} (h : j < i) : Nat.beq j i = false :=
  match e : Nat.beq j i with
  | true => absurd (show i < i from (Nat.eq_of_beq_eq_true e) ▸ h) (Nat.lt_irrefl i)
  | false => rfl

theorem beq_self : ∀ i : Nat, Nat.beq i i = true
  | 0 => rfl
  | i + 1 => beq_self i

theorem upd_self (Bf : Nat → List Nat) (i : Nat) (C : List Nat) : upd Bf i C i = C := by
  show (match Nat.beq i i with | true => C | false => Bf i) = C
  rw [beq_self]

theorem upd_lt (Bf : Nat → List Nat) (i : Nat) (C : List Nat) (j : Nat) (h : j < i) : upd Bf i C j = Bf j := by
  show (match Nat.beq j i with | true => C | false => Bf j) = Bf j
  rw [beq_lt h]

theorem un_upd (Bf : Nat → List Nat) (i : Nat) (C : List Nat) : ∀ T : List Nat, (∀ j, j ∈ T → j < i) →
    un (upd Bf i C) T = un Bf T
  | [], _ => rfl
  | j :: T, h => by
    show upd Bf i C j ++ un (upd Bf i C) T = Bf j ++ un Bf T
    rw [upd_lt Bf i C j (h j (List.Mem.head _)), un_upd Bf i C T (fun j' hj' => h j' (List.Mem.tail _ hj'))]

theorem app_nil {α : Type} : ∀ l : List α, l ++ [] = l
  | [] => rfl
  | x :: l => congrArg (List.cons x) (app_nil l)

theorem un_snoc (Bf : Nat → List Nat) (i : Nat) : ∀ T : List Nat, un Bf (T ++ [i]) = un Bf T ++ Bf i
  | [] => app_nil (Bf i)
  | j :: T => by
    show Bf j ++ un Bf (T ++ [i]) = (Bf j ++ un Bf T) ++ Bf i
    rw [un_snoc Bf i T, app_assoc]

theorem up_snoc : ∀ n a : Nat, up a (n + 1) = up a n ++ [a + n]
  | 0, _ => rfl
  | n + 1, a => by
    show a :: up (a + 1) (n + 1) = a :: (up (a + 1) n ++ [a + (n + 1)])
    rw [up_snoc n (a + 1), show a + 1 + n = a + (n + 1) by lib_nat]

theorem subl_pre : ∀ (Pre B V : List Nat), SubL B V → SubL B (Pre ++ V)
  | [], _, _, h => h
  | p :: Pre, B, V, h => subl_cons p B (Pre ++ V) (subl_pre Pre B V h)

theorem subl_app2 : ∀ (Pre A V B : List Nat), SubL A Pre → SubL B V → SubL (A ++ B) (Pre ++ V)
  | [], A, _, _, hA, hB => match A, hA with
    | [], _ => hB
  | p :: Pre, [], V, B, _, hB => subl_pre (p :: Pre) B V hB
  | _ :: Pre, t :: T, V, B, hA, hB =>
    match hA with
    | Or.inl ⟨e, h⟩ => Or.inl ⟨e, subl_app2 Pre T V B h hB⟩
    | Or.inr h => Or.inr (subl_app2 Pre (t :: T) V B h hB)

theorem lenpw : ∀ N : List Nat, (pw N).length = 2 ^ N.length
  | [] => rfl
  | x :: N => by
    show (pw N ++ (pw N).map (List.cons x)).length = 2 ^ N.length * 2
    rw [len_app, len_map_cons, lenpw N]
    generalize 2 ^ N.length = q; lib_nat

theorem len_mapF {β : Type} (f : List Nat → β) : ∀ L : List (List Nat), (L.map f).length = L.length
  | [] => rfl
  | _ :: L => congrArg Nat.succ (len_mapF f L)

theorem mem_mapF {β : Type} (f : List Nat → β) (T : List Nat) : ∀ L : List (List Nat), T ∈ L → f T ∈ L.map f
  | [], h => nomatch h
  | _ :: _, List.Mem.head _ => List.Mem.head _
  | _ :: L, List.Mem.tail _ h => List.Mem.tail _ (mem_mapF f T L h)

theorem mem_mapF_inv {β : Type} (f : List Nat → β) : ∀ (L : List (List Nat)) (h : β), h ∈ L.map f → ∃ T, T ∈ L ∧ h = f T
  | [], _, hm => nomatch hm
  | T :: _, _, List.Mem.head _ => ⟨T, List.Mem.head _, rfl⟩
  | _ :: L, h, List.Mem.tail _ hm =>
    match mem_mapF_inv f L h hm with
    | ⟨T', h1, h2⟩ => ⟨T', List.Mem.tail _ h1, h2⟩

def dp {α : Type} : Nat → List α → List α
  | 0, l => l
  | _ + 1, [] => []
  | n + 1, _ :: l => dp n l

theorem tk_dp {α : Type} : ∀ (n : Nat) (l : List α), tk n l ++ dp n l = l
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, a :: l => congrArg (List.cons a) (tk_dp n l)

/-- the stacking invariant. -/
def Inv (P : List Nat → Nat) (G : List Nat) (Bf : Nat → List Nat) (i : Nat) (Pre V : List Nat) : Prop :=
  G = Pre ++ V ∧ (∀ T, T ∈ pw (up 0 i) → SubL (un Bf T) Pre ∧ md 2 (P (un Bf T)) = 0) ∧ (∀ j, j < i → Bf j ≠ [])

/-- **One stacking step.** -/
theorem step (P : List Nat → Nat) (G : List Nat) (d : Nat) (hG : CD 2 G d P) (Bf : Nat → List Nat) (i : Nat)
    (Pre V : List Nat) (hI : Inv P G Bf i Pre V) (hV : 2 ^ i * d + 1 ≤ V.length) :
    ∃ Bf' Pre' V', Inv P G Bf' (i + 1) Pre' V' ∧ V'.length + (2 ^ i * d + 1) = V.length := by
  obtain ⟨eG, hT, hne⟩ := hI
  have eV : tk (2 ^ i * d + 1) V ++ dp (2 ^ i * d + 1) V = V := tk_dp _ V
  have hR : (tk (2 ^ i * d + 1) V).length = 2 ^ i * d + 1 := len_tk _ V hV
  generalize tk (2 ^ i * d + 1) V = R at eV hR
  generalize dp (2 ^ i * d + 1) V = V' at eV
  have hRV : SubL R V := by rw [← eV]; exact subl_app V' R R (subl_nil R)
  let hs : List (List Nat → Nat) := (pw (up 0 i)).map (fun T => fun Y => P (un Bf T ++ Y))
  have hsl : hs.length * d < R.length := by
    rw [hR]
    show ((pw (up 0 i)).map (fun T => fun Y => P (un Bf T ++ Y))).length * d < 2 ^ i * d + 1
    rw [len_mapF, lenpw, len_up]
    exact Nat.lt_succ_self _
  have hcd : ∀ h, h ∈ hs → CD 2 R d h := by
    intro h hh
    obtain ⟨T, hTm, e⟩ := mem_mapF_inv _ _ h hh
    rw [e]
    have sub : SubL (un Bf T ++ R) G := by rw [eG]; exact subl_app2 Pre (un Bf T) V R (hT T hTm).1 hRV
    exact CD_shift (by decide) (un Bf T) R d P (CD_sub G _ d P sub hG)
  have h0 : ∀ h, h ∈ hs → md 2 (h []) = 0 := by
    intro h hh
    obtain ⟨T, hTm, e⟩ := mem_mapF_inv _ _ h hh
    rw [e]
    show md 2 (P (un Bf T ++ [])) = 0
    rw [app_nil]; exact (hT T hTm).2
  obtain ⟨C, hC, hCne, hCz⟩ := cz R d hs hcd h0 hsl
  refine ⟨upd Bf i C, Pre ++ R, V', ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [eG, ← eV, app_assoc]
  · intro T' hT'
    rw [up_snoc, Nat.zero_add] at hT'
    have lt_of : ∀ T, SubL T (up 0 i) → ∀ j, j ∈ T → j < i := fun T hs j hj =>
      Nat.lt_of_lt_of_le (mem_up j i 0 (mem_of_subl j T _ hs hj)).2 (Nat.le_of_eq (Nat.zero_add i))
    match subl_snoc i T' (up 0 i) (pw_subl _ T' hT') with
    | Or.inl hs1 =>
      rw [un_upd Bf i C T' (lt_of T' hs1)]
      have t := hT T' (subl_pw _ T' hs1)
      exact ⟨subl_app R _ Pre t.1, t.2⟩
    | Or.inr ⟨T'', e, hs2⟩ =>
      rw [e, un_snoc, un_upd Bf i C T'' (lt_of T'' hs2), upd_self]
      have t := hT T'' (subl_pw _ T'' hs2)
      exact ⟨subl_app2 Pre (un Bf T'') R C t.1 (pw_subl R C hC),
        hCz _ (mem_mapF (fun T => fun Y => P (un Bf T ++ Y)) T'' _ (subl_pw _ T'' hs2))⟩
  · intro j hj
    match Nat.lt_or_ge j i with
    | Or.inl hl => rw [upd_lt Bf i C j hl]; exact hne j hl
    | Or.inr hg =>
      have e : j = i := Nat.le_antisymm (Nat.le_of_lt_succ hj) hg
      rw [e, upd_self]; exact hCne
  · rw [← eV, len_app, hR]; exact Nat.add_comm _ _

def need (d : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, i => (2 ^ i * d + 1) + need d k (i + 1)

theorem cancel : ∀ (n a b : Nat), n + a ≤ b + n → a ≤ b
  | 0, a, b, h => by rw [Nat.zero_add] at h; exact h
  | n + 1, a, b, h => by
    rw [Nat.succ_add] at h
    exact cancel n a b (Nat.le_of_succ_le_succ h)

/-- **k stacking steps.** -/
theorem stack (P : List Nat → Nat) (G : List Nat) (d : Nat) (hG : CD 2 G d P) : ∀ (k i : Nat) (Bf : Nat → List Nat)
    (Pre V : List Nat), Inv P G Bf i Pre V → need d k i ≤ V.length → ∃ Bf' Pre' V', Inv P G Bf' (i + k) Pre' V'
  | 0, _, Bf, Pre, V, hI, _ => ⟨Bf, Pre, V, hI⟩
  | k + 1, i, Bf, Pre, V, hI, hn => by
    obtain ⟨Bf1, Pre1, V1, hI1, hl⟩ := step P G d hG Bf i Pre V hI (Nat.le_trans (Nat.le_add_right _ _) hn)
    have h' : need d k (i + 1) ≤ V1.length := cancel (2 ^ i * d + 1) _ _ (by rw [hl]; exact hn)
    obtain ⟨Bf2, Pre2, V2, hI2⟩ := stack P G d hG k (i + 1) Bf1 Pre1 V1 hI1 h'
    have e : i + 1 + k = i + (k + 1) := Nat.succ_add i k
    exact ⟨Bf2, Pre2, V2, e ▸ hI2⟩

theorem inv0 (P : List Nat → Nat) (G : List Nat) (h0 : md 2 (P []) = 0) : Inv P G (fun _ => []) 0 [] G := by
  refine ⟨rfl, ?_, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  intro T hT
  match T, hT with
  | [], _ => exact ⟨trivial, h0⟩
  | _ :: _, h => exact nomatch h

end LibAccTBStack

#print axioms LibAccTBStack.beq_lt
#print axioms LibAccTBStack.beq_self
#print axioms LibAccTBStack.upd_self
#print axioms LibAccTBStack.upd_lt
#print axioms LibAccTBStack.un_upd
#print axioms LibAccTBStack.app_nil
#print axioms LibAccTBStack.un_snoc
#print axioms LibAccTBStack.up_snoc
#print axioms LibAccTBStack.subl_pre
#print axioms LibAccTBStack.subl_app2
#print axioms LibAccTBStack.lenpw
#print axioms LibAccTBStack.len_mapF
#print axioms LibAccTBStack.mem_mapF
#print axioms LibAccTBStack.mem_mapF_inv
#print axioms LibAccTBStack.tk_dp
#print axioms LibAccTBStack.step
#print axioms LibAccTBStack.cancel
#print axioms LibAccTBStack.stack
#print axioms LibAccTBStack.inv0
