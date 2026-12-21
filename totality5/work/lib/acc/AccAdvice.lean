/-
  lib/acc/AccAdvice.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification step (J4): uniqueness under short
  advice. For an encoding Enc of n-bit words into words of the length of fw, whose distinct codewords agree in at most
  b places, the candidates (n-bit z with agr (Enc z) fw ≥ a, 2a ≥ |fw|) form a list of L distinct words obeying the
  Johnson bound; separating positions (one position where each other candidate differs from y) give advice A with
  |A| + 1 ≤ L such that every candidate agreeing with y on A equals y (amp_unique).
    selT, eqbB, eqL, bitAt, diffIdx, filt, mapE, sepL, allN, agreeOn, DistW, diff_spec, eqL_true, mem_filt, filt_mem,
    mem_cube_len, dist_cube, sep_uniq, sep_len, amp_unique
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccJohnson2
import lib.acc.AccScan

namespace LibAccAdvice
open LibAccJohnson1 LibAccJohnson2 LibAccEwSplit LibAccScan

def selT {α : Type} (b : Bool) (u v : α) : α := match b with
  | true => u
  | false => v

def eqbB (x y : Bool) : Bool := match x, y with
  | false, false => true
  | false, true => false
  | true, false => false
  | true, true => true

def eqL : List Bool → List Bool → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | x :: xs, y :: ys => eqbB x y && eqL xs ys

def bitAt : List Bool → Nat → Bool
  | [], _ => false
  | x :: _, 0 => x
  | _ :: xs, k + 1 => bitAt xs k

def diffIdx : List Bool → List Bool → Nat
  | [], _ => 0
  | _ :: _, [] => 0
  | x :: xs, y :: ys => selT (eqbB x y) (diffIdx xs ys + 1) 0

def filt (p : List Bool → Bool) : List (List Bool) → List (List Bool)
  | [] => []
  | c :: cs => selT (p c) (c :: filt p cs) (filt p cs)

def mapE (E : List Bool → List Bool) : List (List Bool) → List (List Bool)
  | [] => []
  | c :: cs => E c :: mapE E cs

def sepL (y : List Bool) : List (List Bool) → List Nat
  | [] => []
  | c :: cs => selT (eqL c y) (sepL y cs) (diffIdx c y :: sepL y cs)

def allN (p : Nat → Bool) : List Nat → Bool
  | [] => true
  | i :: A => p i && allN p A

def agreeOn (A : List Nat) (y z : List Bool) : Bool := allN (fun i => eqbB (bitAt y i) (bitAt z i)) A

def DistW : List (List Bool) → Prop
  | [] => True
  | c :: cs => (∀ d, d ∈ cs → d ≠ c) ∧ DistW cs

theorem eqbB_true (x y : Bool) (h : eqbB x y = true) : x = y := by
  cases x <;> cases y <;> first | rfl | exact Bool.noConfusion h

theorem eqbB_comm (x y : Bool) : eqbB x y = eqbB y x := by cases x <;> cases y <;> rfl

theorem eqbB_refl (x : Bool) : eqbB x x = true := by cases x <;> rfl

theorem eqL_true : ∀ (c y : List Bool), eqL c y = true → c = y
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | x :: xs, y :: ys, h => by
    cases hb : eqbB x y with
    | false =>
      have h' : (eqbB x y && eqL xs ys) = true := h
      rw [hb] at h'; exact Bool.noConfusion h'
    | true =>
      have h' : (eqbB x y && eqL xs ys) = true := h
      rw [hb] at h'
      rw [eqbB_true x y hb, eqL_true xs ys h']

theorem eqL_refl : ∀ c : List Bool, eqL c c = true
  | [] => rfl
  | x :: xs => by
    show (eqbB x x && eqL xs xs) = true
    rw [eqbB_refl x, eqL_refl xs]; rfl

theorem diff_spec : ∀ (c y : List Bool), c.length = y.length → eqL c y = false →
    eqbB (bitAt c (diffIdx c y)) (bitAt y (diffIdx c y)) = false
  | [], [], _, h => Bool.noConfusion h
  | [], _ :: _, hl, _ => Nat.noConfusion hl
  | _ :: _, [], hl, _ => Nat.noConfusion hl
  | x :: xs, y :: ys, hl, h => by
    cases hb : eqbB x y with
    | false =>
      show eqbB (bitAt (x :: xs) (selT (eqbB x y) (diffIdx xs ys + 1) 0)) (bitAt (y :: ys) (selT (eqbB x y) (diffIdx xs ys + 1) 0)) = false
      rw [hb]; exact hb
    | true =>
      have h' : (eqbB x y && eqL xs ys) = false := h
      rw [hb] at h'
      show eqbB (bitAt (x :: xs) (selT (eqbB x y) (diffIdx xs ys + 1) 0)) (bitAt (y :: ys) (selT (eqbB x y) (diffIdx xs ys + 1) 0)) = false
      rw [hb]
      exact diff_spec xs ys (Nat.succ.inj hl) h'

theorem and_split (a b : Bool) (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | exact Bool.noConfusion h

theorem mem_filt (p : List Bool → Bool) : ∀ (cs : List (List Bool)) (x : List Bool), x ∈ filt p cs → x ∈ cs ∧ p x = true
  | [], _, h => nomatch h
  | c :: cs, x, h => by
    cases hp : p c with
    | false =>
      have h' : x ∈ selT (p c) (c :: filt p cs) (filt p cs) := h
      rw [hp] at h'
      have r := mem_filt p cs x h'
      exact ⟨List.Mem.tail c r.1, r.2⟩
    | true =>
      have h' : x ∈ selT (p c) (c :: filt p cs) (filt p cs) := h
      rw [hp] at h'
      cases h' with
      | head => exact ⟨List.Mem.head cs, hp⟩
      | tail _ h2 =>
        have r := mem_filt p cs x h2
        exact ⟨List.Mem.tail c r.1, r.2⟩

theorem filt_mem (p : List Bool → Bool) : ∀ (cs : List (List Bool)) (x : List Bool), x ∈ cs → p x = true → x ∈ filt p cs
  | [], _, h, _ => nomatch h
  | c :: cs, x, h, hx => by
    show x ∈ selT (p c) (c :: filt p cs) (filt p cs)
    cases h with
    | head => rw [hx]; exact List.Mem.head _
    | tail _ h2 =>
      cases p c with
      | true => exact List.Mem.tail c (filt_mem p cs x h2 hx)
      | false => exact filt_mem p cs x h2 hx

theorem dist_filt (p : List Bool → Bool) : ∀ cs : List (List Bool), DistW cs → DistW (filt p cs)
  | [], _ => trivial
  | c :: cs, ⟨h1, h2⟩ => by
    show DistW (selT (p c) (c :: filt p cs) (filt p cs))
    cases p c with
    | true => exact ⟨fun d hd => h1 d (mem_filt p cs d hd).1, dist_filt p cs h2⟩
    | false => exact dist_filt p cs h2

theorem mem_consL (c : Bool) : ∀ (L : List (List Bool)) (x : List Bool), x ∈ consL c L → ∃ e, x = c :: e ∧ e ∈ L
  | [], _, h => nomatch h
  | a :: L, x, h => by
    cases h with
    | head => exact ⟨a, rfl, List.Mem.head _⟩
    | tail _ h2 =>
      match mem_consL c L x h2 with
      | ⟨e, he, hm⟩ => exact ⟨e, he, List.Mem.tail a hm⟩

theorem mem_app {α : Type} : ∀ (A B : List α) (x : α), x ∈ A ++ B → x ∈ A ∨ x ∈ B
  | [], _, _, h => Or.inr h
  | a :: A, B, x, h => by
    cases h with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ h2 =>
      match mem_app A B x h2 with
      | Or.inl h3 => exact Or.inl (List.Mem.tail a h3)
      | Or.inr h3 => exact Or.inr h3

theorem mem_cube_len : ∀ (n : Nat) (x : List Bool), x ∈ cube n → x.length = n
  | 0, x, h => by
    cases h with
    | head => rfl
    | tail _ h2 => exact nomatch h2
  | n + 1, x, h => by
    have h' : x ∈ consL false (cube n) ++ consL true (cube n) := h
    match mem_app _ _ x h' with
    | Or.inl h1 =>
      match mem_consL false (cube n) x h1 with
      | ⟨e, he, hm⟩ => rw [he]; exact congrArg Nat.succ (mem_cube_len n e hm)
    | Or.inr h1 =>
      match mem_consL true (cube n) x h1 with
      | ⟨e, he, hm⟩ => rw [he]; exact congrArg Nat.succ (mem_cube_len n e hm)

theorem dist_consL (c : Bool) : ∀ L : List (List Bool), DistW L → DistW (consL c L)
  | [], _ => trivial
  | _ :: L, ⟨h1, h2⟩ =>
    ⟨fun d hd he => match mem_consL c L d hd with
      | ⟨e, hde, hm⟩ => h1 e hm (List.cons.inj (hde.symm.trans he)).2, dist_consL c L h2⟩

theorem dist_app : ∀ (A B : List (List Bool)), DistW A → DistW B → (∀ x, x ∈ A → ∀ z, z ∈ B → z ≠ x) → DistW (A ++ B)
  | [], _, _, hB, _ => hB
  | a :: A, B, ⟨h1, h2⟩, hB, hx =>
    ⟨fun d hd => match mem_app A B d hd with
      | Or.inl h3 => h1 d h3
      | Or.inr h3 => hx a (List.Mem.head _) d h3,
     dist_app A B h2 hB (fun x hxA z hz => hx x (List.Mem.tail a hxA) z hz)⟩

theorem dist_cube : ∀ n : Nat, DistW (cube n)
  | 0 => ⟨(fun _ h => nomatch h), trivial⟩
  | n + 1 => by
    show DistW (consL false (cube n) ++ consL true (cube n))
    refine dist_app _ _ (dist_consL false _ (dist_cube n)) (dist_consL true _ (dist_cube n)) ?_
    intro x hx z hz hzx
    match mem_consL false (cube n) x hx, mem_consL true (cube n) z hz with
    | ⟨_, he1, _⟩, ⟨_, he2, _⟩ =>
      have := (List.cons.inj (he2.symm.trans (hzx.trans he1))).1
      exact Bool.noConfusion this

theorem allN_split (p : Nat → Bool) (i : Nat) (A : List Nat) (h : allN p (i :: A) = true) : p i = true ∧ allN p A = true :=
  and_split _ _ h

theorem sep_uniq (y z : List Bool) : ∀ cs : List (List Bool), z ∈ cs → (∀ c, c ∈ cs → c.length = y.length) →
    agreeOn (sepL y cs) y z = true → z = y
  | [], h, _, _ => nomatch h
  | c :: cs, hm, hl, ha => by
    cases hb : eqL c y with
    | true =>
      have ha' : agreeOn (selT (eqL c y) (sepL y cs) (diffIdx c y :: sepL y cs)) y z = true := ha
      rw [hb] at ha'
      cases hm with
      | head => exact eqL_true _ _ hb
      | tail _ h2 => exact sep_uniq y z cs h2 (fun d hd => hl d (List.Mem.tail c hd)) ha'
    | false =>
      have ha' : agreeOn (selT (eqL c y) (sepL y cs) (diffIdx c y :: sepL y cs)) y z = true := ha
      rw [hb] at ha'
      have hs := allN_split _ _ _ ha'
      have d := diff_spec c y (hl c (List.Mem.head cs)) hb
      rw [eqbB_comm] at d
      cases hm with
      | head =>
        rw [d] at hs
        exact Bool.noConfusion hs.1
      | tail _ h2 => exact sep_uniq y z cs h2 (fun d hd => hl d (List.Mem.tail c hd)) hs.2

theorem sep_le (y : List Bool) : ∀ cs : List (List Bool), (sepL y cs).length ≤ cs.length
  | [] => Nat.le_refl 0
  | c :: cs => by
    show (selT (eqL c y) (sepL y cs) (diffIdx c y :: sepL y cs)).length ≤ cs.length + 1
    cases eqL c y with
    | true => exact Nat.le_trans (sep_le y cs) (Nat.le_succ _)
    | false => exact Nat.succ_le_succ (sep_le y cs)

theorem sep_len (y : List Bool) : ∀ cs : List (List Bool), y ∈ cs → (sepL y cs).length + 1 ≤ cs.length
  | [], h => nomatch h
  | c :: cs, hm => by
    show (selT (eqL c y) (sepL y cs) (diffIdx c y :: sepL y cs)).length + 1 ≤ cs.length + 1
    cases hm with
    | head =>
      rw [eqL_refl]
      exact Nat.succ_le_succ (sep_le y cs)
    | tail _ h2 =>
      cases eqL c y with
      | true => exact Nat.le_trans (sep_len y cs h2) (Nat.le_succ _)
      | false => exact Nat.succ_le_succ (sep_len y cs h2)

theorem len_mapE (E : List Bool → List Bool) : ∀ cs : List (List Bool), (mapE E cs).length = cs.length
  | [] => rfl
  | _ :: cs => congrArg Nat.succ (len_mapE E cs)

/-- **Uniqueness under short advice (amplification step J4).** -/
theorem amp_unique (Enc : List Bool → List Bool) (n a b : Nat) (fw y : List Bool)
    (hE : ∀ z, z.length = n → (Enc z).length = fw.length)
    (hD : ∀ z1 z2, z1.length = n → z2.length = n → z1 ≠ z2 → agr (Enc z1) (Enc z2) ≤ b)
    (ha : fw.length ≤ 2 * a) (hy : y.length = n) (hya : a ≤ agr (Enc y) fw) :
    ∃ (A : List Nat) (L : Nat), A.length + 1 ≤ L ∧
      L * (2 * (a * a)) + L * (fw.length * fw.length) + fw.length * b
        ≤ fw.length * fw.length + L * (fw.length * b) + L * (2 * fw.length * a) ∧
      ∀ z, z.length = n → a ≤ agr (Enc z) fw → agreeOn A y z = true → z = y := by
  let p : List Bool → Bool := fun z => Nat.ble a (agr (Enc z) fw)
  let cs := filt p (cube n)
  have hlen : ∀ c, c ∈ cs → c.length = n := fun c hc => mem_cube_len n c (mem_filt p _ c hc).1
  have hyc : y ∈ cs := filt_mem p _ y (mem_cube_of_len n y hy) (Nat.ble_eq_true_of_le hya)
  have hdist : DistW cs := dist_filt p _ (dist_cube n)
  have hAL : ∀ ds : List (List Bool), (∀ c, c ∈ ds → c.length = n) → AllLen fw.length (mapE Enc ds) := by
    intro ds
    induction ds with
    | nil => intro _; trivial
    | cons c ds ih => intro h; exact ⟨hE c (h c (List.Mem.head _)), ih (fun d hd => h d (List.Mem.tail c hd))⟩
  have hAG : ∀ ds : List (List Bool), (∀ c, c ∈ ds → p c = true) → AllGe a fw (mapE Enc ds) := by
    intro ds
    induction ds with
    | nil => intro _; trivial
    | cons c ds ih => intro h; exact ⟨Nat.le_of_ble_eq_true (h c (List.Mem.head _)), ih (fun d hd => h d (List.Mem.tail c hd))⟩
  have hPair : ∀ ds : List (List Bool), (∀ c, c ∈ ds → c.length = n) → DistW ds → PairLe b (mapE Enc ds) := by
    intro ds
    induction ds with
    | nil => intro _ _; trivial
    | cons c ds ih =>
      intro h hd
      refine ⟨?_, ih (fun d hm => h d (List.Mem.tail c hm)) hd.2⟩
      have ap : ∀ es : List (List Bool), (∀ d, d ∈ es → d.length = n ∧ d ≠ c) → AllPair b (Enc c) (mapE Enc es) := by
        intro es
        induction es with
        | nil => intro _; trivial
        | cons e es ih2 =>
          intro he
          have h0 := he e (List.Mem.head _)
          have hc := h c (List.Mem.head _)
          exact ⟨⟨hD c e hc h0.1 (fun q => h0.2 q.symm), hD e c h0.1 hc h0.2⟩, ih2 (fun d hm => he d (List.Mem.tail e hm))⟩
      exact ap ds (fun d hm => ⟨h d (List.Mem.tail c hm), hd.1 d hm⟩)
  have hne : 1 ≤ (mapE Enc cs).length := by
    rw [len_mapE]
    exact Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) (sep_len y cs hyc)
  have hj := johnson fw (mapE Enc cs) a b (hAL cs hlen) (hPair cs hlen hdist)
    (hAG cs (fun c hc => (mem_filt p _ c hc).2)) ha hne
  rw [len_mapE] at hj
  refine ⟨sepL y cs, cs.length, sep_len y cs hyc, hj, ?_⟩
  intro z hz hza hag
  exact sep_uniq y z cs (filt_mem p _ z (mem_cube_of_len n z hz) (Nat.ble_eq_true_of_le hza))
    (fun c hc => (hlen c hc).trans hy.symm) hag

end LibAccAdvice

#print axioms LibAccAdvice.eqbB_true
#print axioms LibAccAdvice.eqbB_comm
#print axioms LibAccAdvice.eqbB_refl
#print axioms LibAccAdvice.eqL_true
#print axioms LibAccAdvice.eqL_refl
#print axioms LibAccAdvice.diff_spec
#print axioms LibAccAdvice.and_split
#print axioms LibAccAdvice.mem_filt
#print axioms LibAccAdvice.filt_mem
#print axioms LibAccAdvice.dist_filt
#print axioms LibAccAdvice.mem_consL
#print axioms LibAccAdvice.mem_app
#print axioms LibAccAdvice.mem_cube_len
#print axioms LibAccAdvice.dist_consL
#print axioms LibAccAdvice.dist_app
#print axioms LibAccAdvice.dist_cube
#print axioms LibAccAdvice.allN_split
#print axioms LibAccAdvice.sep_uniq
#print axioms LibAccAdvice.sep_le
#print axioms LibAccAdvice.sep_len
#print axioms LibAccAdvice.len_mapE
#print axioms LibAccAdvice.amp_unique
