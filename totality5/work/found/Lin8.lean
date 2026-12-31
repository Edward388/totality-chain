/-
  T190 (Lindström), part 8. found/Lin8 — the combined structure C_n built
  from two n-equivalent normal structures (A, RA, v) and (B, RB, w): the
  elements of A and of B, the levels 0..n, and the codes (m, L) of finite
  lists of pairs L that are m-equivalent at their own valuations. Symbols:
  0 equality, 1 A, 2 B, 3 levels, 4 predecessor, 5 codes, 6 level of a code,
  7 graph, 8 the top level n, 2r+12 / 2r+13 the copies of r in A / in B.
  C_n is normal and satisfies θ_τ and the chain sentences Ch k for k ≤ n.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Lin7

namespace Found

namespace Lind

open FO FOCT NBGc

inductive CU (A B : Type) where
  | a : A → CU A B
  | b : B → CU A B
  | lv : Nat → CU A B
  | cd : Nat → List (A × B) → CU A B

section C

variable {A B : Type} (RA : Nat → List A → Prop) (RB : Nat → List B → Prop) (τ : List (Nat × Nat))
  (n : Nat) (v : Nat → A) (w : Nat → B)

def lvA : List (A × B) → Nat → A
  | [] => v
  | p :: L => ext (lvA L) p.1

def lvB : List (A × B) → Nat → B
  | [] => w
  | p :: L => ext (lvB L) p.2

def good (m : Nat) (L : List (A × B)) : Prop := EQ RA RB τ m (lenB L) (lvA v L) (lvB w L)

def RcHi (k : Nat) (l : List (CU A B)) : Prop :=
  (∃ q xs, k = 2 * q ∧ l = lmap CU.a xs ∧ RA q xs) ∨ (∃ q ys, k = 2 * q + 1 ∧ l = lmap CU.b ys ∧ RB q ys)

def Rc : Nat → List (CU A B) → Prop
  | 0, l => ∃ x, l = [x, x]
  | 1, l => ∃ x, l = [CU.a x]
  | 2, l => ∃ y, l = [CU.b y]
  | 3, l => ∃ m, l = [CU.lv m] ∧ m ≤ n
  | 4, l => ∃ m, l = [CU.lv m, CU.lv (m + 1)] ∧ m + 1 ≤ n
  | 5, l => ∃ m L, l = [CU.cd m L] ∧ m ≤ n ∧ good RA RB τ v w m L
  | 6, l => ∃ m L, l = [CU.cd m L, CU.lv m] ∧ m ≤ n ∧ good RA RB τ v w m L
  | 7, l => ∃ m L x y, l = [CU.cd m L, CU.a x, CU.b y] ∧ m ≤ n ∧ good RA RB τ v w m L ∧ (x, y) ∈ L
  | 8, l => l = [CU.lv n]
  | 9, _ => False
  | 10, _ => False
  | 11, _ => False
  | k + 12, l => RcHi RA RB k l

/-! ## basic facts -/

theorem rc_normal : Normal (Rc RA RB τ n v w) := fun x y =>
  ⟨fun ⟨z, h⟩ => have h1 := List.cons.inj h
      have h2 := List.cons.inj h1.2
      h1.1.trans h2.1.symm,
   fun e => ⟨x, by rw [e]⟩⟩

theorem eq_down : (m k : Nat) → {v : Nat → A} → {w : Nat → B} → EQ RA RB τ (m + 1) k v w → EQ RA RB τ m k v w
  | 0, _, _, _, h => h.1
  | m + 1, _, _, _, h => ⟨h.1, fun a => match h.2.1 a with | ⟨b, hb⟩ => ⟨b, eq_down m _ hb⟩,
      fun b => match h.2.2 b with | ⟨a, ha⟩ => ⟨a, eq_down m _ ha⟩⟩

theorem eq_le (m k : Nat) {v : Nat → A} {w : Nat → B} : (j : Nat) → EQ RA RB τ (m + j) k v w → EQ RA RB τ m k v w
  | 0, h => h
  | j + 1, h => eq_le m k j (eq_down RA RB τ (m + j) k h)

theorem le_split {m n' : Nat} (hle : m ≤ n') : ∃ j, n' = m + j := by
  induction hle with
  | refl => exact ⟨0, rfl⟩
  | step _ ih => match ih with | ⟨j, e⟩ => exact ⟨j + 1, by rw [e]; rfl⟩

theorem eq_of_le {m n' k : Nat} {v : Nat → A} {w : Nat → B} (hle : m ≤ n') (h : EQ RA RB τ n' k v w) :
    EQ RA RB τ m k v w := by
  match le_split hle with
  | ⟨j, e⟩ =>
    rw [e] at h
    exact eq_le RA RB τ m k j h

theorem pos (v : Nat → A) (w : Nat → B) : (L : List (A × B)) → ∀ x y, (x, y) ∈ L →
    ∃ i, i < lenB L ∧ lvA v L i = x ∧ lvB w L i = y
  | p :: L, x, y, m => by
    cases m with
    | head => exact ⟨0, Nat.zero_lt_succ _, rfl, rfl⟩
    | tail _ m' => match pos v w L x y m' with
      | ⟨i, hi, e1, e2⟩ => exact ⟨i + 1, Nat.succ_lt_succ hi, e1, e2⟩

theorem idx (v : Nat → A) (w : Nat → B) (L : List (A × B)) : (L' : List (A × B)) → (∀ q, q ∈ L' → q ∈ L) →
    ∃ l : List Nat, lenN l = lenB L' ∧ (∀ i, i ∈ l → i < lenB L) ∧ mapD (lvA v L) l = fstL L' ∧ mapD (lvB w L) l = sndL L'
  | [], _ => ⟨[], rfl, (fun _ m => nomatch m), rfl, rfl⟩
  | q :: L', h => match pos v w L q.1 q.2 (h q (.head _)), idx v w L L' (fun x m => h x (.tail _ m)) with
    | ⟨i, hi, e1, e2⟩, ⟨l, hl, hlt, f1, f2⟩ => ⟨i :: l, congrArg (· + 1) hl, fun j m => by
        cases m with
        | head => exact hi
        | tail _ m' => exact hlt j m',
      by show lvA v L i :: mapD (lvA v L) l = q.1 :: fstL L'; rw [e1, f1],
      by show lvB w L i :: mapD (lvB w L) l = q.2 :: sndL L'; rw [e2, f2]⟩

theorem two_inj : (q q' : Nat) → 2 * q = 2 * q' → q = q'
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Nat.noConfusion h
  | _ + 1, 0, h => Nat.noConfusion h
  | q + 1, q' + 1, h => congrArg (· + 1) (two_inj q q' (Nat.succ.inj (Nat.succ.inj h)))

theorem two_ne : (q q' : Nat) → 2 * q = 2 * q' + 1 → False
  | 0, 0, h => Nat.noConfusion h
  | 0, _ + 1, h => Nat.noConfusion h
  | _ + 1, 0, h => Nat.noConfusion (Nat.succ.inj h)
  | q + 1, q' + 1, h => two_ne q q' (Nat.succ.inj (Nat.succ.inj h))

theorem lmap_inj {X Y : Type} (f : X → Y) (hf : ∀ x x', f x = f x' → x = x') :
    (l l' : List X) → lmap f l = lmap f l' → l = l'
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: l, x' :: l', h => have e := List.cons.inj h
      by rw [hf x x' e.1, lmap_inj f hf l l' e.2]

theorem rcA (q : Nat) (xs : List A) : Rc RA RB τ n v w (cA q) (lmap CU.a xs) ↔ RA q xs :=
  ⟨fun h => h.elim (fun ⟨q', xs', e1, e2, r⟩ => by
      have eq := two_inj q q' e1
      have ex := lmap_inj CU.a (fun _ _ e => CU.a.inj e) xs xs' e2
      rw [eq, ex]; exact r)
    (fun ⟨q', _, e1, _, _⟩ => (two_ne q q' e1).elim),
   fun r => .inl ⟨q, xs, rfl, rfl, r⟩⟩

theorem rcB (q : Nat) (ys : List B) : Rc RA RB τ n v w (cB q) (lmap CU.b ys) ↔ RB q ys :=
  ⟨fun h => h.elim (fun ⟨q', _, e1, _, _⟩ => (two_ne q' q e1.symm).elim)
    (fun ⟨q', ys', e1, e2, r⟩ => by
      have eq := two_inj q q' (Nat.succ.inj e1)
      have ey := lmap_inj CU.b (fun _ _ e => CU.b.inj e) ys ys' e2
      rw [eq, ey]; exact r),
   fun r => .inr ⟨q, ys, rfl, rfl, r⟩⟩

theorem inj1 {X : Type} {x x' : X} (h : [x] = [x']) : x = x' := (List.cons.inj h).1
theorem inj2 {X : Type} {x y x' y' : X} (h : [x, y] = [x', y']) : x = x' ∧ y = y' :=
  ⟨(List.cons.inj h).1, (List.cons.inj (List.cons.inj h).2).1⟩
theorem inj3 {X : Type} {x y z x' y' z' : X} (h : [x, y, z] = [x', y', z']) : x = x' ∧ y = y' ∧ z = z' :=
  ⟨(List.cons.inj h).1, (List.cons.inj (List.cons.inj h).2).1, (List.cons.inj (List.cons.inj (List.cons.inj h).2).2).1⟩

section Th

variable (hA : Normal RA) (hB : Normal RB) (h02 : (0, 2) ∈ τ) (hE : EQ RA RB τ n 0 v w)

include hE in
theorem sT1 (ρ : Nat → CU A B) : Sat (Rc RA RB τ n v w) T1 ρ := by
  intro u ⟨m, hm, hmn⟩
  have hu : u = CU.lv m := inj1 hm
  subst hu
  have g : good RA RB τ v w m [] := eq_of_le RA RB τ hmn hE
  exact ⟨CU.cd m [], ⟨m, [], rfl, hmn, g⟩, ⟨m, [], rfl, hmn, g⟩⟩

theorem sT2 (ρ : Nat → CU A B) : Sat (Rc RA RB τ n v w) T2 ρ := by
  intro p u u' ⟨⟨m, L, e6, hmn, g⟩, ⟨m', e4, hm'⟩⟩ x ⟨a, ex⟩
  have hp : p = CU.cd m L := (inj2 e6).1
  have hu : u = CU.lv m := (inj2 e6).2
  have hu' : u' = CU.lv m' := (inj2 e4).1
  have hu2 : u = CU.lv (m' + 1) := (inj2 e4).2
  have hx : x = CU.a a := inj1 ex
  have hmm : m = m' + 1 := CU.lv.inj (hu.symm.trans hu2)
  subst hp hu' hx hmm
  match g.2.1 a with
  | ⟨b, hb⟩ =>
  refine ⟨CU.cd m' ((a, b) :: L), ⟨m', (a, b) :: L, rfl, Nat.le_of_succ_le hm', hb⟩, ?_,
    CU.b b, ⟨b, rfl⟩, ⟨m', (a, b) :: L, a, b, rfl, Nat.le_of_succ_le hm', hb, .head _⟩⟩
  intro x' y' ⟨m2, L2, x0, y0, e7, _, _, mem⟩
  have e7' := inj3 e7
  have ep : CU.cd (m' + 1) L = CU.cd m2 L2 := e7'.1
  have hx' : x' = CU.a x0 := e7'.2.1
  have hy' : y' = CU.b y0 := e7'.2.2
  have eL : L = L2 := (CU.cd.inj ep).2
  subst hx' hy'
  rw [← eL] at mem
  exact ⟨m', (a, b) :: L, x0, y0, rfl, Nat.le_of_succ_le hm', hb, .tail _ mem⟩

theorem sT3 (ρ : Nat → CU A B) : Sat (Rc RA RB τ n v w) T3 ρ := by
  intro p u u' ⟨⟨m, L, e6, hmn, g⟩, ⟨m', e4, hm'⟩⟩ y ⟨b, ey⟩
  have hp : p = CU.cd m L := (inj2 e6).1
  have hu : u = CU.lv m := (inj2 e6).2
  have hu' : u' = CU.lv m' := (inj2 e4).1
  have hu2 : u = CU.lv (m' + 1) := (inj2 e4).2
  have hy : y = CU.b b := inj1 ey
  have hmm : m = m' + 1 := CU.lv.inj (hu.symm.trans hu2)
  subst hp hu' hy hmm
  match g.2.2 b with
  | ⟨a, ha⟩ =>
  refine ⟨CU.cd m' ((a, b) :: L), ⟨m', (a, b) :: L, rfl, Nat.le_of_succ_le hm', ha⟩, ?_,
    CU.a a, ⟨a, rfl⟩, ⟨m', (a, b) :: L, a, b, rfl, Nat.le_of_succ_le hm', ha, .head _⟩⟩
  intro x' y' ⟨m2, L2, x0, y0, e7, _, _, mem⟩
  have e7' := inj3 e7
  have ep : CU.cd (m' + 1) L = CU.cd m2 L2 := e7'.1
  have hx' : x' = CU.a x0 := e7'.2.1
  have hy' : y' = CU.b y0 := e7'.2.2
  have eL : L = L2 := (CU.cd.inj ep).2
  subst hx' hy'
  rw [← eL] at mem
  exact ⟨m', (a, b) :: L, x0, y0, rfl, Nat.le_of_succ_le hm', ha, .tail _ mem⟩

include hA hB h02 in
theorem sT4 (ρ : Nat → CU A B) : Sat (Rc RA RB τ n v w) T4 ρ := by
  intro p x y x' y' ⟨⟨m, L, a, b, e1, _, g, mem1⟩, ⟨m2, L2, a', b', e2, _, _, mem2⟩⟩
  have e1' := inj3 e1
  have e2' := inj3 e2
  have hp1 : p = CU.cd m L := e1'.1
  have hp2 : p = CU.cd m2 L2 := e2'.1
  have hx : x = CU.a a := e1'.2.1
  have hy : y = CU.b b := e1'.2.2
  have hx' : x' = CU.a a' := e2'.2.1
  have hy' : y' = CU.b b' := e2'.2.2
  have eL : L2 = L := (CU.cd.inj (hp2.symm.trans hp1)).2
  subst hx hy hx' hy'
  rw [eL] at mem2
  match pos v w L a b mem1, pos v w L a' b' mem2 with
  | ⟨i, hi, ai, bi⟩, ⟨j, hj, aj, bj⟩ =>
  have at0 := eq_atm RA RB τ m (lenB L) g 0 [i, j] ⟨h02, fun q hq => by
    cases hq with
    | head => exact hi
    | tail _ hq' => cases hq' with
      | head => exact hj
      | tail _ h'' => exact nomatch h''⟩
  have at1 : RA 0 [a, a'] ↔ RB 0 [b, b'] := by
    have h := at0
    have e1a : mapD (lvA v L) [i, j] = [a, a'] := by show [lvA v L i, lvA v L j] = [a, a']; rw [ai, aj]
    have e1b : mapD (lvB w L) [i, j] = [b, b'] := by show [lvB w L i, lvB w L j] = [b, b']; rw [bi, bj]
    rw [e1a, e1b] at h
    exact h
  have ab : a = a' ↔ b = b' := ((hA a a').symm.trans at1).trans (hB b b')
  show ((∃ z, [CU.a a, CU.a a'] = [z, z]) → (∃ z, [(CU.b b : CU A B), CU.b b'] = [z, z])) ∧
    ((∃ z, [(CU.b b : CU A B), CU.b b'] = [z, z]) → (∃ z, [(CU.a a : CU A B), CU.a a'] = [z, z]))
  refine ⟨fun ⟨z, hz⟩ => ?_, fun ⟨z, hz⟩ => ?_⟩
  · have hz' := inj2 hz
    have ebb := ab.1 (CU.a.inj (hz'.1.trans hz'.2.symm))
    exact ⟨CU.b b, by rw [ebb]⟩
  · have hz' := inj2 hz
    have eaa := ab.2 (CU.b.inj (hz'.1.trans hz'.2.symm))
    exact ⟨CU.a a, by rw [eaa]⟩

theorem sT6 (ρ : Nat → CU A B) : Sat (Rc RA RB τ n v w) T6 ρ := by
  intro p x y ⟨m, L, a, b, e7, _, _, _⟩
  have hx : x = CU.a a := (inj3 e7).2.1
  have hy : y = CU.b b := (inj3 e7).2.2
  subst hx hy
  exact ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩

theorem sT8 (ρ : Nat → CU A B) : Sat (Rc RA RB τ n v w) T8 ρ := by
  intro u a b ⟨⟨m1, e1, _⟩, ⟨m2, e2, _⟩⟩
  have ha : a = CU.lv m1 := (inj2 e1).1
  have hb : b = CU.lv m2 := (inj2 e2).1
  have hu1 : u = CU.lv (m1 + 1) := (inj2 e1).2
  have hu2 : u = CU.lv (m2 + 1) := (inj2 e2).2
  have em' : m1 = m2 := Nat.succ.inj (CU.lv.inj (hu1.symm.trans hu2))
  subst ha hb em'
  exact ⟨CU.lv m1, rfl⟩

theorem sT9 (ρ : Nat → CU A B) : Sat (Rc RA RB τ n v w) T9 ρ := by
  intro c c' ⟨e1, e2⟩
  have h1 : c = CU.lv n := inj1 e1
  have h2 : c' = CU.lv n := inj1 e2
  subst h1 h2
  exact ⟨CU.lv n, rfl⟩

theorem sNA (ρ : Nat → CU A B) : Sat (Rc RA RB τ n v w) NA ρ := ⟨CU.a (v 0), v 0, rfl⟩
theorem sNB (ρ : Nat → CU A B) : Sat (Rc RA RB τ n v w) NB ρ := ⟨CU.b (w 0), w 0, rfl⟩

theorem unwrap (m : Nat) (L : List (A × B)) (p : CU A B) (hp : p = CU.cd m L) : (l : List (CU A B × CU A B)) →
    (∀ q, q ∈ l → Rc RA RB τ n v w 7 [p, q.1, q.2]) →
    ∃ L' : List (A × B), (∀ q, q ∈ L' → q ∈ L) ∧ fstL l = lmap CU.a (fstL L') ∧ sndL l = lmap CU.b (sndL L')
  | [], _ => ⟨[], (fun _ m => nomatch m), rfl, rfl⟩
  | q :: l, h => match h q (.head _), unwrap m L p hp l (fun x m => h x (.tail _ m)) with
    | ⟨m2, L2, a, b, e7, _, _, mem⟩, ⟨L', sub, f1, f2⟩ => by
      have e7' := inj3 e7
      have eL : L2 = L := (CU.cd.inj (e7'.1.symm.trans hp)).2
      rw [eL] at mem
      have h1 : q.1 = CU.a a := e7'.2.1
      have h2 : q.2 = CU.b b := e7'.2.2
      refine ⟨(a, b) :: L', fun x mx => ?_, ?_, ?_⟩
      · cases mx with
        | head => exact mem
        | tail _ m' => exact sub x m'
      · show q.1 :: fstL l = CU.a a :: lmap CU.a (fstL L'); rw [h1, f1]
      · show q.2 :: sndL l = CU.b b :: lmap CU.b (sndL L'); rw [h2, f2]

include hE in
theorem sPres (r ar : Nat) (hτ : (r, ar) ∈ τ) (ρ : Nat → CU A B) :
    Sat (Rc RA RB τ n v w) (presF 7 (cA r) (cB r) ar) ρ := by
  refine (sat_presL _ 7 (cA r) (cB r) ar ρ).2 (fun p l el hl => ?_)
  match l, el, hl with
  | [], el, _ =>
    have e0 : ar = 0 := el.symm
    rw [e0] at hτ
    have at0 := eq_atm RA RB τ n 0 hE r [] ⟨hτ, fun _ m => nomatch m⟩
    exact (rcA RA RB τ n v w r []).trans (at0.trans (rcB RA RB τ n v w r []).symm)
  | q0 :: l', el, hl =>
    match hl q0 (.head _) with
    | ⟨m, L, a, b, e7, _, g, _⟩ =>
    have hp : p = CU.cd m L := (inj3 e7).1
    match unwrap RA RB τ n v w m L p hp (q0 :: l') hl with
    | ⟨L', sub, f1, f2⟩ =>
    match idx v w L L' sub with
    | ⟨ix, hlen, hlt, m1, m2⟩ =>
    have hlenL : lenB L' = ar := by
      have a1 : lenB (fstL (q0 :: l')) = lenB (lmap (CU.a (B := B)) (fstL L')) := by rw [f1]
      rw [len_fst, len_lmap, len_fst] at a1
      exact a1.symm.trans el
    have at1 := eq_atm RA RB τ m (lenB L) g r ix ⟨by rw [hlen, hlenL]; exact hτ, hlt⟩
    rw [m1, m2] at at1
    rw [f1, f2]
    exact (rcA RA RB τ n v w r _).trans (at1.trans (rcB RA RB τ n v w r _).symm)

theorem chain_at : (k j : Nat) → k ≤ j → j ≤ n → ∀ ρ : Nat → CU A B,
    Sat (Rc RA RB τ n v w) (chainF k) (ext ρ (CU.lv j))
  | 0, _, _, _, _ => fun h => h
  | k + 1, 0, h, _, _ => (Nat.not_succ_le_zero k h).elim
  | k + 1, j + 1, h, hj, _ => ⟨CU.lv j, ⟨j, rfl, hj⟩, ⟨j, rfl, Nat.le_of_succ_le hj⟩,
      chain_at k j (Nat.le_of_succ_le_succ h) (Nat.le_of_succ_le hj) _⟩

theorem sCh (k : Nat) (hk : k ≤ n) (ρ : Nat → CU A B) : Sat (Rc RA RB τ n v w) (Ch k) ρ :=
  ⟨CU.lv n, rfl, ⟨n, rfl, Nat.le_refl n⟩, chain_at RA RB τ n v w k n hk (Nat.le_refl n) ρ⟩

include hA hB h02 hE in
theorem sTheta (ρ : Nat → CU A B) : Sat (Rc RA RB τ n v w) (theta τ) ρ :=
  (sat_conjL _ _ ρ).2 (fun x hx => (mem_appL _ _ hx).elim
    (fun h => by
      cases h with
      | head => exact sT1 RA RB τ n v w hE ρ
      | tail _ h => cases h with
        | head => exact sT2 RA RB τ n v w ρ
        | tail _ h => cases h with
          | head => exact sT3 RA RB τ n v w ρ
          | tail _ h => cases h with
            | head => exact sT4 RA RB τ n v w hA hB h02 ρ
            | tail _ h => cases h with
              | head => exact sT6 RA RB τ n v w ρ
              | tail _ h => cases h with
                | head => exact sT8 RA RB τ n v w ρ
                | tail _ h => cases h with
                  | head => exact sT9 RA RB τ n v w ρ
                  | tail _ h => cases h with
                    | head => exact sNA RA RB τ n v w ρ
                    | tail _ h => cases h with
                      | head => exact sNB RA RB τ n v w ρ
                      | tail _ h => exact nomatch h)
    (fun h => match mem_lmap _ h with
      | ⟨q, hq, e⟩ => by rw [e]; exact sPres RA RB τ n v w hE q.1 q.2 hq ρ))

end Th

end C

end Lind

end Found

#print axioms Found.Lind.Rc
#print axioms Found.Lind.rc_normal
#print axioms Found.Lind.eq_of_le
#print axioms Found.Lind.idx
#print axioms Found.Lind.rcA
#print axioms Found.Lind.rcB
#print axioms Found.Lind.sT1
#print axioms Found.Lind.sT2
#print axioms Found.Lind.sT3
#print axioms Found.Lind.sT4
#print axioms Found.Lind.sT6
#print axioms Found.Lind.sT8
#print axioms Found.Lind.sT9
#print axioms Found.Lind.sPres
#print axioms Found.Lind.sCh
#print axioms Found.Lind.sTheta
#print axioms Found.Lind.eq_down
#print axioms Found.Lind.eq_le
#print axioms Found.Lind.le_split
#print axioms Found.Lind.pos
#print axioms Found.Lind.two_inj
#print axioms Found.Lind.two_ne
#print axioms Found.Lind.lmap_inj
#print axioms Found.Lind.inj1
#print axioms Found.Lind.inj2
#print axioms Found.Lind.inj3
#print axioms Found.Lind.sNA
#print axioms Found.Lind.sNB
#print axioms Found.Lind.unwrap
#print axioms Found.Lind.chain_at
