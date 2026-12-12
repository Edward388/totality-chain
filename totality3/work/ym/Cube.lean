/-
  ym/Cube — T45, G17d-3: the coordinate box {0, …, n−1}^d as an explicit list.
    rng0 n = [0, …, n−1],  cube n d = all lists of length d with entries < n
    mem_cube   x.length = d, all entries < n ⇒ memL x (cube n d)
  Lean 4 core only, no axioms.
-/
import ym.Degree
import ym.ZdLinks

namespace Cube

open YMChain Degree

def rng0 : Nat → List Nat
  | 0 => []
  | n + 1 => rng0 n ++ [n]

def consAll (vs : List (List Nat)) : List Nat → List (List Nat)
  | [] => []
  | c :: cs => vs.map (fun v => c :: v) ++ consAll vs cs

def cube (n : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | d + 1 => consAll (cube n d) (rng0 n)

/-- entries all < n -/
def allLt (n : Nat) : List Nat → Prop
  | [] => True
  | a :: x => a < n ∧ allLt n x

theorem memL_append_l {α : Type} : ∀ (l m : List α) (a : α), memL a l → memL a (l ++ m)
  | [], _, _, h => False.elim h
  | b :: l, m, a, h => by
    cases h with
    | inl e => exact Or.inl e
    | inr h' => exact Or.inr (memL_append_l l m a h')

theorem memL_append_r {α : Type} : ∀ (l m : List α) (a : α), memL a m → memL a (l ++ m)
  | [], _, _, h => h
  | _ :: l, m, a, h => Or.inr (memL_append_r l m a h)

theorem memL_append_inv {α : Type} : ∀ (l m : List α) (a : α), memL a (l ++ m) → memL a l ∨ memL a m
  | [], _, _, h => Or.inr h
  | b :: l, m, a, h => by
    cases h with
    | inl e => exact Or.inl (Or.inl e)
    | inr h' =>
      rcases memL_append_inv l m a h' with h1 | h2
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h2

theorem mem_rng0 : ∀ n c, c < n → memL c (rng0 n)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, c, h => by
    cases Nat.lt_or_ge c n with
    | inl hl => exact memL_append_l _ _ _ (mem_rng0 n c hl)
    | inr hg =>
      have e : c = n := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      exact memL_append_r _ _ _ (Or.inl e)

theorem mem_map_cons (c : Nat) : ∀ (vs : List (List Nat)) (v : List Nat), memL v vs → memL (c :: v) (vs.map (fun v => c :: v))
  | [], _, h => False.elim h
  | w :: vs, v, h => by
    cases h with
    | inl e => exact Or.inl (by rw [e])
    | inr h' => exact Or.inr (mem_map_cons c vs v h')

theorem mem_consAll (vs : List (List Nat)) (v : List Nat) (hv : memL v vs) :
    ∀ (cs : List Nat) (c : Nat), memL c cs → memL (c :: v) (consAll vs cs)
  | [], _, h => False.elim h
  | c' :: cs, c, h => by
    cases h with
    | inl e => rw [e]; exact memL_append_l _ _ _ (mem_map_cons c' vs v hv)
    | inr h' => exact memL_append_r _ _ _ (mem_consAll vs v hv cs c h')

theorem mem_cube (n : Nat) : ∀ (d : Nat) (x : List Nat), x.length = d → allLt n x → memL x (cube n d)
  | 0, [], _, _ => Or.inl rfl
  | 0, _ :: _, h, _ => absurd h Nat.noConfusion
  | _ + 1, [], h, _ => absurd h Nat.noConfusion
  | d + 1, a :: x, h, ha => mem_consAll (cube n d) x (mem_cube n d x (Nat.succ.inj h) ha.2) (rng0 n) a (mem_rng0 n a ha.1)

open ZdLinks

/-- all pairs a < b < d -/
def pairs : Nat → List (Nat × Nat)
  | 0 => []
  | d + 1 => pairs d ++ (rng0 d).map (fun a => (a, d))

def withPairs (ps : List (Nat × Nat)) : List (List Nat) → List Pq
  | [] => []
  | x :: xs => ps.map (fun ab => (x, ab.1, ab.2)) ++ withPairs ps xs

/-- the plaquettes (x, a, b), x ∈ {0..n−1}^d, a < b < d -/
def boxP (n d : Nat) : List Pq := withPairs (pairs d) (cube n d)

def withDirs (ms : List Nat) : List (List Nat) → List Lk
  | [] => []
  | x :: xs => ms.map (fun μ => (x, μ)) ++ withDirs ms xs

/-- the links (x, μ), x ∈ {0..n}^d, μ < d -/
def boxL (n d : Nat) : List Lk := withDirs (rng0 d) (cube (n + 1) d)

theorem mem_map_f {α β : Type} (f : α → β) : ∀ (l : List α) (a : α), memL a l → memL (f a) (l.map f)
  | [], _, h => False.elim h
  | b :: l, a, h => by
    cases h with
    | inl e => exact Or.inl (by rw [e])
    | inr h' => exact Or.inr (mem_map_f f l a h')

theorem mem_pairs : ∀ (d a b : Nat), a < b → b < d → memL (a, b) (pairs d)
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | d + 1, a, b, hab, hb => by
    cases Nat.lt_or_ge b d with
    | inl hl => exact memL_append_l _ _ _ (mem_pairs d a b hab hl)
    | inr hg =>
      have e : b = d := Nat.le_antisymm (Nat.le_of_lt_succ hb) hg
      subst e
      exact memL_append_r _ _ _ (mem_map_f (fun a => (a, b)) (rng0 b) a (mem_rng0 b a hab))

theorem mem_withPairs (ps : List (Nat × Nat)) (ab : Nat × Nat) (hab : memL ab ps) :
    ∀ (xs : List (List Nat)) (x : List Nat), memL x xs → memL (x, ab.1, ab.2) (withPairs ps xs)
  | [], _, h => False.elim h
  | y :: xs, x, h => by
    cases h with
    | inl e => rw [e]; exact memL_append_l _ _ _ (mem_map_f (fun ab => (y, ab.1, ab.2)) ps ab hab)
    | inr h' => exact memL_append_r _ _ _ (mem_withPairs ps ab hab xs x h')

theorem mem_boxP (n d : Nat) (x : List Nat) (a b : Nat) (hx : x.length = d) (hlt : allLt n x) (hab : a < b) (hb : b < d) :
    memL (x, a, b) (boxP n d) :=
  mem_withPairs (pairs d) (a, b) (mem_pairs d a b hab hb) (cube n d) x (mem_cube n d x hx hlt)

theorem mem_withDirs (ms : List Nat) (μ : Nat) (hμ : memL μ ms) :
    ∀ (xs : List (List Nat)) (x : List Nat), memL x xs → memL (x, μ) (withDirs ms xs)
  | [], _, h => False.elim h
  | y :: xs, x, h => by
    cases h with
    | inl e => rw [e]; exact memL_append_l _ _ _ (mem_map_f (fun μ => (y, μ)) ms μ hμ)
    | inr h' => exact memL_append_r _ _ _ (mem_withDirs ms μ hμ xs x h')

theorem mem_boxL (n d : Nat) (x : List Nat) (μ : Nat) (hx : x.length = d) (hlt : allLt (n + 1) x) (hμ : μ < d) :
    memL (x, μ) (boxL n d) :=
  mem_withDirs (rng0 d) μ (mem_rng0 d μ hμ) (cube (n + 1) d) x (mem_cube (n + 1) d x hx hlt)

theorem len_shf : ∀ (x : List Nat) (c : Nat), (shf x c).length = x.length
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: x, c + 1 => congrArg Nat.succ (len_shf x c)

theorem allLt_mono (n m : Nat) (h : n ≤ m) : ∀ x : List Nat, allLt n x → allLt m x
  | [], _ => trivial
  | _ :: x, hx => ⟨Nat.lt_of_lt_of_le hx.1 h, allLt_mono n m h x hx.2⟩

theorem allLt_shf (n : Nat) : ∀ (x : List Nat) (c : Nat), allLt n x → nthN x c + 1 < n → allLt n (shf x c)
  | [], _, _, _ => trivial
  | _ :: _, 0, hx, h => ⟨h, hx.2⟩
  | _ :: x, c + 1, hx, h => ⟨hx.1, allLt_shf n x c hx.2 h⟩

theorem nthN_shf_self : ∀ (x : List Nat) (c : Nat), c < x.length → nthN (shf x c) c = nthN x c + 1
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: x, c + 1, h => nthN_shf_self x c (Nat.lt_of_succ_lt_succ h)

end Cube

#print axioms Cube.mem_rng0
#print axioms Cube.mem_cube
#print axioms Cube.mem_boxP
#print axioms Cube.mem_boxL
#print axioms Cube.allLt_shf
#print axioms Cube.nthN_shf_self
