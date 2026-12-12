/-
  lang/Orbit42 — T43, cycle 422: orbits of a free action of Z/4 × Z/2 counted by sums (tool for 8 | #E(𝔽_p)).

    tp f i         f applied i times;  act s t i j y = s^j (t^i y)
    act_comp       act a b (act c d y) = act (c + a) (d + b) y      (s t = t s)
    act_id         act (4i) (2j) y = y                               (t⁴ = s² = id)
    m8, one_min8   the least of eight distinct codes is attained exactly once
    orbit42        t⁴ = s² = id, st = ts, H invariant, H = 0 at points fixed by one of the seven non-identity act i j
                   ⟹ Σ H = 8·Σ H·[x least in its orbit]
  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import lang.OrbitV4
import lang.G5Two

namespace Orbit42

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum Orbit5 Orbit4
open FiniteRecChain (ite_pos' ite_neg')

section General
variable {G : Type}

def tp (f : G → G) : Nat → G → G
  | 0, y => y
  | i + 1, y => f (tp f i y)

def act (s t : G → G) (i j : Nat) (y : G) : G := tp s j (tp t i y)

theorem tp_add (f : G → G) : ∀ a b y, tp f a (tp f b y) = tp f (b + a) y
  | 0, _, _ => rfl
  | a + 1, b, y => by show f (tp f a (tp f b y)) = f (tp f (b + a) y); rw [tp_add f a b y]

theorem tp_comm1 (s t : G → G) (hst : ∀ y, s (t y) = t (s y)) : ∀ i y, s (tp t i y) = tp t i (s y)
  | 0, _ => rfl
  | i + 1, y => by show s (t (tp t i y)) = t (tp t i (s y)); rw [hst, tp_comm1 s t hst i y]

theorem tp_comm (s t : G → G) (hst : ∀ y, s (t y) = t (s y)) : ∀ j i y, tp s j (tp t i y) = tp t i (tp s j y)
  | 0, _, _ => rfl
  | j + 1, i, y => by show s (tp s j (tp t i y)) = tp t i (s (tp s j y)); rw [tp_comm s t hst j i y, tp_comm1 s t hst]

theorem act_comp {s t : G → G} (hst : ∀ y, s (t y) = t (s y)) (a b c d : Nat) (y : G) :
    act s t a b (act s t c d y) = act s t (c + a) (d + b) y := by
  show tp s b (tp t a (tp s d (tp t c y))) = tp s (d + b) (tp t (c + a) y)
  rw [← tp_comm s t hst d a, tp_add, tp_add, tp_comm s t hst]

theorem tp_mul (f : G → G) (k : Nat) (hk : ∀ y, tp f k y = y) : ∀ i y, tp f (k * i) y = y
  | 0, _ => rfl
  | i + 1, y => by rw [show k * (i + 1) = k * i + k by lib_nat, ← tp_add, hk, tp_mul f k hk i y]

theorem act_id {s t : G → G} (ht : ∀ y, tp t 4 y = y) (hs : ∀ y, tp s 2 y = y) (i j : Nat) (y : G) :
    act s t (4 * i) (2 * j) y = y := by
  show tp s (2 * j) (tp t (4 * i) y) = y
  rw [tp_mul t 4 ht, tp_mul s 2 hs]

theorem act_red4 {s t : G → G} {ht : ∀ y, tp t 4 y = y} (k j : Nat) (y : G) : act s t (k + 4) j y = act s t k j y := by
  show tp s j (tp t (k + 4) y) = tp s j (tp t k y)
  rw [← tp_add, ht]

theorem act_red2 {s t : G → G} {hs : ∀ y, tp s 2 y = y} (i k : Nat) (y : G) : act s t i (k + 2) y = act s t i k y := by
  show tp s (k + 2) (tp t i y) = tp s k (tp t i y)
  rw [← tp_add, hs]

def m8 (c0 c1 c2 c3 c4 c5 c6 c7 : Nat) : Nat := mn (m4 c0 c1 c2 c3) (m4 c4 c5 c6 c7)

theorem eqI_ne (a b : Nat) (h : a ≠ b) : eqI a b = 0 := ite_neg' _ _ h

theorem one_min8 (c0 c1 c2 c3 c4 c5 c6 c7 : Nat) (h01 : c0 ≠ c1) (h02 : c0 ≠ c2) (h03 : c0 ≠ c3) (h04 : c0 ≠ c4) (h05 : c0 ≠ c5) (h06 : c0 ≠ c6) (h07 : c0 ≠ c7) (h12 : c1 ≠ c2) (h13 : c1 ≠ c3) (h14 : c1 ≠ c4) (h15 : c1 ≠ c5) (h16 : c1 ≠ c6) (h17 : c1 ≠ c7) (h23 : c2 ≠ c3) (h24 : c2 ≠ c4) (h25 : c2 ≠ c5) (h26 : c2 ≠ c6) (h27 : c2 ≠ c7) (h34 : c3 ≠ c4) (h35 : c3 ≠ c5) (h36 : c3 ≠ c6) (h37 : c3 ≠ c7) (h45 : c4 ≠ c5) (h46 : c4 ≠ c6) (h47 : c4 ≠ c7) (h56 : c5 ≠ c6) (h57 : c5 ≠ c7) (h67 : c6 ≠ c7) :
    eqI c0 (m8 c0 c1 c2 c3 c4 c5 c6 c7) + eqI c1 (m8 c0 c1 c2 c3 c4 c5 c6 c7) + eqI c2 (m8 c0 c1 c2 c3 c4 c5 c6 c7) +
    eqI c3 (m8 c0 c1 c2 c3 c4 c5 c6 c7) + eqI c4 (m8 c0 c1 c2 c3 c4 c5 c6 c7) + eqI c5 (m8 c0 c1 c2 c3 c4 c5 c6 c7) +
    eqI c6 (m8 c0 c1 c2 c3 c4 c5 c6 c7) + eqI c7 (m8 c0 c1 c2 c3 c4 c5 c6 c7) = 1 := by
  unfold m8
  rcases mn_or (m4 c0 c1 c2 c3) (m4 c4 c5 c6 c7) with hm | hm <;> rw [hm]
  · have h1 := one_min4 c0 c1 c2 c3 h01 h02 h03 h12 h13 h23
    have z : ∀ c, c ≠ c0 → c ≠ c1 → c ≠ c2 → c ≠ c3 → eqI c (m4 c0 c1 c2 c3) = 0 := fun c n0 n1 n2 n3 => by
      apply eqI_ne
      rcases m4_mem c0 c1 c2 c3 with e | e | e | e <;> rw [e]
      · exact n0
      · exact n1
      · exact n2
      · exact n3
    rw [z c4 (Ne.symm h04) (Ne.symm h14) (Ne.symm h24) (Ne.symm h34), z c5 (Ne.symm h05) (Ne.symm h15) (Ne.symm h25) (Ne.symm h35),
      z c6 (Ne.symm h06) (Ne.symm h16) (Ne.symm h26) (Ne.symm h36), z c7 (Ne.symm h07) (Ne.symm h17) (Ne.symm h27) (Ne.symm h37)]
    rw [← h1]; lib_int
  · have h1 := one_min4 c4 c5 c6 c7 h45 h46 h47 h56 h57 h67
    have z : ∀ c, c ≠ c4 → c ≠ c5 → c ≠ c6 → c ≠ c7 → eqI c (m4 c4 c5 c6 c7) = 0 := fun c n0 n1 n2 n3 => by
      apply eqI_ne
      rcases m4_mem c4 c5 c6 c7 with e | e | e | e <;> rw [e]
      · exact n0
      · exact n1
      · exact n2
      · exact n3
    rw [z c0 h04 h05 h06 h07, z c1 h14 h15 h16 h17, z c2 h24 h25 h26 h27, z c3 h34 h35 h36 h37]
    rw [← h1]; lib_int

theorem act_t {s t : G → G} (i j : Nat) (y : G) : act s t i j (t y) = act s t (i + 1) j y := by
  show tp s j (tp t i (tp t 1 y)) = tp s j (tp t (i + 1) y)
  rw [tp_add]; rw [Nat.add_comm 1 i]

theorem act_s {s t : G → G} (hst : ∀ y, s (t y) = t (s y)) (i j : Nat) (y : G) : act s t i j (s y) = act s t i (j + 1) y := by
  show tp s j (tp t i (tp s 1 y)) = tp s (j + 1) (tp t i y)
  rw [← tp_comm s t hst, tp_add, Nat.add_comm 1 j]

theorem M_t {s t : G → G} (ht : ∀ y, tp t 4 y = y) (code : G → Nat) (x : G) : m8 (code (act s t 0 0 (t x))) (code (act s t 1 0 (t x))) (code (act s t 2 0 (t x))) (code (act s t 3 0 (t x))) (code (act s t 0 1 (t x))) (code (act s t 1 1 (t x))) (code (act s t 2 1 (t x))) (code (act s t 3 1 (t x))) = m8 (code (act s t 0 0 x)) (code (act s t 1 0 x)) (code (act s t 2 0 x)) (code (act s t 3 0 x)) (code (act s t 0 1 x)) (code (act s t 1 1 x)) (code (act s t 2 1 x)) (code (act s t 3 1 x)) := by
  rw [act_t, act_t, act_t, act_t, act_t, act_t, act_t, act_t]
  rw [act_red4 (ht := ht) 0 0, act_red4 (ht := ht) 0 1]
  show m8 (code (act s t 1 0 x)) (code (act s t 2 0 x)) (code (act s t 3 0 x)) (code (act s t 0 0 x)) (code (act s t 1 1 x)) (code (act s t 2 1 x)) (code (act s t 3 1 x)) (code (act s t 0 1 x)) = _
  unfold m8
  rw [m4_rot (code (act s t 0 0 x)) (code (act s t 1 0 x)) (code (act s t 2 0 x)) (code (act s t 3 0 x)), m4_rot (code (act s t 0 1 x)) (code (act s t 1 1 x)) (code (act s t 2 1 x)) (code (act s t 3 1 x))]

theorem M_s {s t : G → G} (hs : ∀ y, tp s 2 y = y) (hst : ∀ y, s (t y) = t (s y)) (code : G → Nat) (x : G) : m8 (code (act s t 0 0 (s x))) (code (act s t 1 0 (s x))) (code (act s t 2 0 (s x))) (code (act s t 3 0 (s x))) (code (act s t 0 1 (s x))) (code (act s t 1 1 (s x))) (code (act s t 2 1 (s x))) (code (act s t 3 1 (s x))) = m8 (code (act s t 0 0 x)) (code (act s t 1 0 x)) (code (act s t 2 0 x)) (code (act s t 3 0 x)) (code (act s t 0 1 x)) (code (act s t 1 1 x)) (code (act s t 2 1 x)) (code (act s t 3 1 x)) := by
  rw [act_s hst, act_s hst, act_s hst, act_s hst, act_s hst, act_s hst, act_s hst, act_s hst]
  rw [act_red2 (hs := hs) 0 0, act_red2 (hs := hs) 1 0, act_red2 (hs := hs) 2 0, act_red2 (hs := hs) 3 0]
  show m8 (code (act s t 0 1 x)) (code (act s t 1 1 x)) (code (act s t 2 1 x)) (code (act s t 3 1 x)) (code (act s t 0 0 x)) (code (act s t 1 0 x)) (code (act s t 2 0 x)) (code (act s t 3 0 x)) = _
  unfold m8
  exact G5Two.mn_comm (m4 (code (act s t 0 0 x)) (code (act s t 1 0 x)) (code (act s t 2 0 x)) (code (act s t 3 0 x))) (m4 (code (act s t 0 1 x)) (code (act s t 1 1 x)) (code (act s t 2 1 x)) (code (act s t 3 1 x)))

theorem orbit42 [DecidableEq G] (els : List G) (hc : Complete LibInt.intR els) (code : G → Nat) (hinj : ∀ u v, code u = code v → u = v)
    (s t : G → G) (hs : ∀ y, tp s 2 y = y) (ht : ∀ y, tp t 4 y = y) (hst : ∀ y, s (t y) = t (s y))
    (H : G → Int) (hHs : ∀ x, H (s x) = H x) (hHt : ∀ x, H (t x) = H x)
    (hfix : ∀ x, (act s t 1 0 x = x ∨ act s t 2 0 x = x ∨ act s t 3 0 x = x ∨ act s t 0 1 x = x ∨ act s t 1 1 x = x ∨ act s t 2 1 x = x ∨ act s t 3 1 x = x) → H x = 0) :
    sumK LibInt.intR H els = 8 * sumK LibInt.intR (fun x => H x * eqI (code x) (m8 (code (act s t 0 0 x)) (code (act s t 1 0 x)) (code (act s t 2 0 x)) (code (act s t 3 0 x)) (code (act s t 0 1 x)) (code (act s t 1 1 x)) (code (act s t 2 1 x)) (code (act s t 3 1 x)))) els := by
  let Lf : G → Int := fun y => eqI (code y) (m8 (code (act s t 0 0 y)) (code (act s t 1 0 y)) (code (act s t 2 0 y)) (code (act s t 3 0 y)) (code (act s t 0 1 y)) (code (act s t 1 1 y)) (code (act s t 2 1 y)) (code (act s t 3 1 y)))
  have hMt : ∀ i y, m8 (code (act s t 0 0 (tp t i y))) (code (act s t 1 0 (tp t i y))) (code (act s t 2 0 (tp t i y))) (code (act s t 3 0 (tp t i y))) (code (act s t 0 1 (tp t i y))) (code (act s t 1 1 (tp t i y))) (code (act s t 2 1 (tp t i y))) (code (act s t 3 1 (tp t i y))) = m8 (code (act s t 0 0 y)) (code (act s t 1 0 y)) (code (act s t 2 0 y)) (code (act s t 3 0 y)) (code (act s t 0 1 y)) (code (act s t 1 1 y)) (code (act s t 2 1 y)) (code (act s t 3 1 y)) := fun i => by
    induction i with
    | zero => intro y; rfl
    | succ i ih => intro y; show m8 (code (act s t 0 0 (t (tp t i y)))) (code (act s t 1 0 (t (tp t i y)))) (code (act s t 2 0 (t (tp t i y)))) (code (act s t 3 0 (t (tp t i y)))) (code (act s t 0 1 (t (tp t i y)))) (code (act s t 1 1 (t (tp t i y)))) (code (act s t 2 1 (t (tp t i y)))) (code (act s t 3 1 (t (tp t i y)))) = _; rw [M_t ht code, ih]
  have hMs : ∀ j y, m8 (code (act s t 0 0 (tp s j y))) (code (act s t 1 0 (tp s j y))) (code (act s t 2 0 (tp s j y))) (code (act s t 3 0 (tp s j y))) (code (act s t 0 1 (tp s j y))) (code (act s t 1 1 (tp s j y))) (code (act s t 2 1 (tp s j y))) (code (act s t 3 1 (tp s j y))) = m8 (code (act s t 0 0 y)) (code (act s t 1 0 y)) (code (act s t 2 0 y)) (code (act s t 3 0 y)) (code (act s t 0 1 y)) (code (act s t 1 1 y)) (code (act s t 2 1 y)) (code (act s t 3 1 y)) := fun j => by
    induction j with
    | zero => intro y; rfl
    | succ j ih => intro y; show m8 (code (act s t 0 0 (s (tp s j y)))) (code (act s t 1 0 (s (tp s j y)))) (code (act s t 2 0 (s (tp s j y)))) (code (act s t 3 0 (s (tp s j y)))) (code (act s t 0 1 (s (tp s j y)))) (code (act s t 1 1 (s (tp s j y)))) (code (act s t 2 1 (s (tp s j y)))) (code (act s t 3 1 (s (tp s j y)))) = _; rw [M_s hs hst code, ih]
  have hLact : ∀ i j y, Lf (act s t i j y) = eqI (code (act s t i j y)) (m8 (code (act s t 0 0 y)) (code (act s t 1 0 y)) (code (act s t 2 0 y)) (code (act s t 3 0 y)) (code (act s t 0 1 y)) (code (act s t 1 1 y)) (code (act s t 2 1 y)) (code (act s t 3 1 y))) := fun i j y => by
    show eqI _ (m8 (code (act s t 0 0 (tp s j (tp t i y)))) (code (act s t 1 0 (tp s j (tp t i y)))) (code (act s t 2 0 (tp s j (tp t i y)))) (code (act s t 3 0 (tp s j (tp t i y)))) (code (act s t 0 1 (tp s j (tp t i y)))) (code (act s t 1 1 (tp s j (tp t i y)))) (code (act s t 2 1 (tp s j (tp t i y)))) (code (act s t 3 1 (tp s j (tp t i y))))) = _; rw [hMs, hMt]
  have hHt' : ∀ i y, H (tp t i y) = H y := fun i => by
    induction i with
    | zero => intro y; rfl
    | succ i ih => intro y; show H (t (tp t i y)) = _; rw [hHt, ih]
  have hHs' : ∀ j y, H (tp s j y) = H y := fun j => by
    induction j with
    | zero => intro y; rfl
    | succ j ih => intro y; show H (s (tp s j y)) = _; rw [hHs, ih]
  have hHact : ∀ i j y, H (act s t i j y) = H y := fun i j y => by show H (tp s j (tp t i y)) = _; rw [hHs', hHt']
  have hpt : ∀ x, H x = H x * Lf (act s t 0 0 x) + H x * Lf (act s t 1 0 x) + H x * Lf (act s t 2 0 x) + H x * Lf (act s t 3 0 x) + H x * Lf (act s t 0 1 x) + H x * Lf (act s t 1 1 x) + H x * Lf (act s t 2 1 x) + H x * Lf (act s t 3 1 x) := fun x => by
    by_cases hx : (act s t 1 0 x = x ∨ act s t 2 0 x = x ∨ act s t 3 0 x = x ∨ act s t 0 1 x = x ∨ act s t 1 1 x = x ∨ act s t 2 1 x = x ∨ act s t 3 1 x = x)
    · rw [hfix x hx]; lib_int
    · rw [hLact 0 0 x, hLact 1 0, hLact 2 0, hLact 3 0, hLact 0 1, hLact 1 1, hLact 2 1, hLact 3 1]
      have d01 : code (act s t 0 0 x) ≠ code (act s t 1 0 x) := fun e => hx (by
        have e1 := congrArg (act s t 3 0) (hinj _ _ e)
        have e2 : act s t 3 0 x = act s t 4 0 x := by rw [act_comp hst, act_comp hst] at e1; exact e1
        rw [show act s t 4 0 x = x from act_id ht hs 1 0 x] at e2
        exact Or.inr (Or.inr (Or.inl e2)))
      have d02 : code (act s t 0 0 x) ≠ code (act s t 2 0 x) := fun e => hx (by
        have e1 := congrArg (act s t 6 0) (hinj _ _ e)
        have e2 : act s t 6 0 x = act s t 8 0 x := by rw [act_comp hst, act_comp hst] at e1; exact e1
        rw [show act s t 8 0 x = x from act_id ht hs 2 0 x] at e2
        rw [show (6 : Nat) = 2 + 4 from rfl, act_red4 (ht := ht)] at e2; exact Or.inr (Or.inl e2))
      have d03 : code (act s t 0 0 x) ≠ code (act s t 3 0 x) := fun e => hx (by
        have e1 := congrArg (act s t 9 0) (hinj _ _ e)
        have e2 : act s t 9 0 x = act s t 12 0 x := by rw [act_comp hst, act_comp hst] at e1; exact e1
        rw [show act s t 12 0 x = x from act_id ht hs 3 0 x] at e2
        rw [show (9 : Nat) = 5 + 4 from rfl, act_red4 (ht := ht)] at e2; rw [show (5 : Nat) = 1 + 4 from rfl, act_red4 (ht := ht)] at e2; exact Or.inl e2)
      have d04 : code (act s t 0 0 x) ≠ code (act s t 0 1 x) := fun e => hx (by
        have e1 := congrArg (act s t 0 1) (hinj _ _ e)
        have e2 : act s t 0 1 x = act s t 0 2 x := by rw [act_comp hst, act_comp hst] at e1; exact e1
        rw [show act s t 0 2 x = x from act_id ht hs 0 1 x] at e2
        exact Or.inr (Or.inr (Or.inr (Or.inl e2))))
      have d05 : code (act s t 0 0 x) ≠ code (act s t 1 1 x) := fun e => hx (by
        have e1 := congrArg (act s t 3 1) (hinj _ _ e)
        have e2 : act s t 3 1 x = act s t 4 2 x := by rw [act_comp hst, act_comp hst] at e1; exact e1
        rw [show act s t 4 2 x = x from act_id ht hs 1 1 x] at e2
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (e2)))))))
      have d06 : code (act s t 0 0 x) ≠ code (act s t 2 1 x) := fun e => hx (by
        have e1 := congrArg (act s t 6 1) (hinj _ _ e)
        have e2 : act s t 6 1 x = act s t 8 2 x := by rw [act_comp hst, act_comp hst] at e1; exact e1
        rw [show act s t 8 2 x = x from act_id ht hs 2 1 x] at e2
        rw [show (6 : Nat) = 2 + 4 from rfl, act_red4 (ht := ht)] at e2; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e2))))))
      have d07 : code (act s t 0 0 x) ≠ code (act s t 3 1 x) := fun e => hx (by
        have e1 := congrArg (act s t 9 1) (hinj _ _ e)
        have e2 : act s t 9 1 x = act s t 12 2 x := by rw [act_comp hst, act_comp hst] at e1; exact e1
        rw [show act s t 12 2 x = x from act_id ht hs 3 1 x] at e2
        rw [show (9 : Nat) = 5 + 4 from rfl, act_red4 (ht := ht)] at e2; rw [show (5 : Nat) = 1 + 4 from rfl, act_red4 (ht := ht)] at e2; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e2)))))
      have d12 : code (act s t 1 0 x) ≠ code (act s t 2 0 x) := fun e => hx (by
        have e1 := congrArg (act s t 6 0) (hinj _ _ e)
        have e2 : act s t 7 0 x = act s t 8 0 x := by rw [act_comp hst, act_comp hst] at e1; exact e1
        rw [show act s t 8 0 x = x from act_id ht hs 2 0 x] at e2
        rw [show (7 : Nat) = 3 + 4 from rfl, act_red4 (ht := ht)] at e2; exact Or.inr (Or.inr (Or.inl e2)))
      have d13 : code (act s t 1 0 x) ≠ code (act s t 3 0 x) := fun e => hx (by
        have e1 := congrArg (act s t 9 0) (hinj _ _ e)
        have e2 : act s t 10 0 x = act s t 12 0 x := by rw [act_comp hst, act_comp hst] at e1; exact e1
        rw [show act s t 12 0 x = x from act_id ht hs 3 0 x] at e2
        rw [show (10 : Nat) = 6 + 4 from rfl, act_red4 (ht := ht)] at e2; rw [show (6 : Nat) = 2 + 4 from rfl, act_red4 (ht := ht)] at e2; exact Or.inr (Or.inl e2))
      have d14 : code (act s t 1 0 x) ≠ code (act s t 0 1 x) := fun e => hx (by
        have e1 := congrArg (act s t 0 1) (hinj _ _ e)
        have e2 : act s t 1 1 x = act s t 0 2 x := by rw [act_comp hst, act_comp hst] at e1; exact e1
        rw [show act s t 0 2 x = x from act_id ht hs 0 1 x] at e2
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e2)))))
      have d15 : code (act s t 1 0 x) ≠ code (act s t 1 1 x) := fun e => hx (by
        have e1 := congrArg (act s t 3 1) (hinj _ _ e)
        have e2 : act s t 4 1 x = act s t 4 2 x := by rw [act_comp hst, act_comp hst] at e1; exact e1
        rw [show act s t 4 2 x = x from act_id ht hs 1 1 x] at e2
        rw [show (4 : Nat) = 0 + 4 from rfl, act_red4 (ht := ht)] at e2; exact Or.inr (Or.inr (Or.inr (Or.inl e2))))
      have d16 : code (act s t 1 0 x) ≠ code (act s t 2 1 x) := fun e => hx (by
        have e1 := congrArg (act s t 6 1) (hinj _ _ e)
        have e2 : act s t 7 1 x = act s t 8 2 x := by rw [act_comp hst, act_comp hst] at e1; exact e1
        rw [show act s t 8 2 x = x from act_id ht hs 2 1 x] at e2
        rw [show (7 : Nat) = 3 + 4 from rfl, act_red4 (ht := ht)] at e2; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (e2)))))))
      have d17 : code (act s t 1 0 x) ≠ code (act s t 3 1 x) := fun e => hx (by
        have e1 := congrArg (act s t 9 1) (hinj _ _ e)
        have e2 : act s t 10 1 x = act s t 12 2 x := by rw [act_comp hst, act_comp hst] at e1; exact e1
        rw [show act s t 12 2 x = x from act_id ht hs 3 1 x] at e2
        rw [show (10 : Nat) = 6 + 4 from rfl, act_red4 (ht := ht)] at e2; rw [show (6 : Nat) = 2 + 4 from rfl, act_red4 (ht := ht)] at e2; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e2))))))
      have d23 : code (act s t 2 0 x) ≠ code (act s t 3 0 x) := fun e => hx (by
        have e1 := congrArg (act s t 9 0) (hinj _ _ e)
        have e2 : act s t 11 0 x = act s t 12 0 x := by rw [act_comp hst, act_comp hst] at e1; exact e1
        rw [show act s t 12 0 x = x from act_id ht hs 3 0 x] at e2
        rw [show (11 : Nat) = 7 + 4 from rfl, act_red4 (ht := ht)] at e2; rw [show (7 : Nat) = 3 + 4 from rfl, act_red4 (ht := ht)] at e2; exact Or.inr (Or.inr (Or.inl e2)))
      have d24 : code (act s t 2 0 x) ≠ code (act s t 0 1 x) := fun e => hx (by
        have e1 := congrArg (act s t 0 1) (hinj _ _ e)
        have e2 : act s t 2 1 x = act s t 0 2 x := by rw [act_comp hst, act_comp hst] at e1; exact e1
        rw [show act s t 0 2 x = x from act_id ht hs 0 1 x] at e2
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e2))))))
      have d25 : code (act s t 2 0 x) ≠ code (act s t 1 1 x) := fun e => hx (by
        have e1 := congrArg (act s t 3 1) (hinj _ _ e)
        have e2 : act s t 5 1 x = act s t 4 2 x := by rw [act_comp hst, act_comp hst] at e1; exact e1
        rw [show act s t 4 2 x = x from act_id ht hs 1 1 x] at e2
        rw [show (5 : Nat) = 1 + 4 from rfl, act_red4 (ht := ht)] at e2; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e2)))))
      have d26 : code (act s t 2 0 x) ≠ code (act s t 2 1 x) := fun e => hx (by
        have e1 := congrArg (act s t 6 1) (hinj _ _ e)
        have e2 : act s t 8 1 x = act s t 8 2 x := by rw [act_comp hst, act_comp hst] at e1; exact e1
        rw [show act s t 8 2 x = x from act_id ht hs 2 1 x] at e2
        rw [show (8 : Nat) = 4 + 4 from rfl, act_red4 (ht := ht)] at e2; rw [show (4 : Nat) = 0 + 4 from rfl, act_red4 (ht := ht)] at e2; exact Or.inr (Or.inr (Or.inr (Or.inl e2))))
      have d27 : code (act s t 2 0 x) ≠ code (act s t 3 1 x) := fun e => hx (by
        have e1 := congrArg (act s t 9 1) (hinj _ _ e)
        have e2 : act s t 11 1 x = act s t 12 2 x := by rw [act_comp hst, act_comp hst] at e1; exact e1
        rw [show act s t 12 2 x = x from act_id ht hs 3 1 x] at e2
        rw [show (11 : Nat) = 7 + 4 from rfl, act_red4 (ht := ht)] at e2; rw [show (7 : Nat) = 3 + 4 from rfl, act_red4 (ht := ht)] at e2; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (e2)))))))
      have d34 : code (act s t 3 0 x) ≠ code (act s t 0 1 x) := fun e => hx (by
        have e1 := congrArg (act s t 0 1) (hinj _ _ e)
        have e2 : act s t 3 1 x = act s t 0 2 x := by rw [act_comp hst, act_comp hst] at e1; exact e1
        rw [show act s t 0 2 x = x from act_id ht hs 0 1 x] at e2
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (e2)))))))
      have d35 : code (act s t 3 0 x) ≠ code (act s t 1 1 x) := fun e => hx (by
        have e1 := congrArg (act s t 3 1) (hinj _ _ e)
        have e2 : act s t 6 1 x = act s t 4 2 x := by rw [act_comp hst, act_comp hst] at e1; exact e1
        rw [show act s t 4 2 x = x from act_id ht hs 1 1 x] at e2
        rw [show (6 : Nat) = 2 + 4 from rfl, act_red4 (ht := ht)] at e2; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e2))))))
      have d36 : code (act s t 3 0 x) ≠ code (act s t 2 1 x) := fun e => hx (by
        have e1 := congrArg (act s t 6 1) (hinj _ _ e)
        have e2 : act s t 9 1 x = act s t 8 2 x := by rw [act_comp hst, act_comp hst] at e1; exact e1
        rw [show act s t 8 2 x = x from act_id ht hs 2 1 x] at e2
        rw [show (9 : Nat) = 5 + 4 from rfl, act_red4 (ht := ht)] at e2; rw [show (5 : Nat) = 1 + 4 from rfl, act_red4 (ht := ht)] at e2; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e2)))))
      have d37 : code (act s t 3 0 x) ≠ code (act s t 3 1 x) := fun e => hx (by
        have e1 := congrArg (act s t 9 1) (hinj _ _ e)
        have e2 : act s t 12 1 x = act s t 12 2 x := by rw [act_comp hst, act_comp hst] at e1; exact e1
        rw [show act s t 12 2 x = x from act_id ht hs 3 1 x] at e2
        rw [show (12 : Nat) = 8 + 4 from rfl, act_red4 (ht := ht)] at e2; rw [show (8 : Nat) = 4 + 4 from rfl, act_red4 (ht := ht)] at e2; rw [show (4 : Nat) = 0 + 4 from rfl, act_red4 (ht := ht)] at e2; exact Or.inr (Or.inr (Or.inr (Or.inl e2))))
      have d45 : code (act s t 0 1 x) ≠ code (act s t 1 1 x) := fun e => hx (by
        have e1 := congrArg (act s t 3 1) (hinj _ _ e)
        have e2 : act s t 3 2 x = act s t 4 2 x := by rw [act_comp hst, act_comp hst] at e1; exact e1
        rw [show act s t 4 2 x = x from act_id ht hs 1 1 x] at e2
        rw [show (2 : Nat) = 0 + 2 from rfl, act_red2 (hs := hs)] at e2; exact Or.inr (Or.inr (Or.inl e2)))
      have d46 : code (act s t 0 1 x) ≠ code (act s t 2 1 x) := fun e => hx (by
        have e1 := congrArg (act s t 6 1) (hinj _ _ e)
        have e2 : act s t 6 2 x = act s t 8 2 x := by rw [act_comp hst, act_comp hst] at e1; exact e1
        rw [show act s t 8 2 x = x from act_id ht hs 2 1 x] at e2
        rw [show (6 : Nat) = 2 + 4 from rfl, act_red4 (ht := ht)] at e2; rw [show (2 : Nat) = 0 + 2 from rfl, act_red2 (hs := hs)] at e2; exact Or.inr (Or.inl e2))
      have d47 : code (act s t 0 1 x) ≠ code (act s t 3 1 x) := fun e => hx (by
        have e1 := congrArg (act s t 9 1) (hinj _ _ e)
        have e2 : act s t 9 2 x = act s t 12 2 x := by rw [act_comp hst, act_comp hst] at e1; exact e1
        rw [show act s t 12 2 x = x from act_id ht hs 3 1 x] at e2
        rw [show (9 : Nat) = 5 + 4 from rfl, act_red4 (ht := ht)] at e2; rw [show (5 : Nat) = 1 + 4 from rfl, act_red4 (ht := ht)] at e2; rw [show (2 : Nat) = 0 + 2 from rfl, act_red2 (hs := hs)] at e2; exact Or.inl e2)
      have d56 : code (act s t 1 1 x) ≠ code (act s t 2 1 x) := fun e => hx (by
        have e1 := congrArg (act s t 6 1) (hinj _ _ e)
        have e2 : act s t 7 2 x = act s t 8 2 x := by rw [act_comp hst, act_comp hst] at e1; exact e1
        rw [show act s t 8 2 x = x from act_id ht hs 2 1 x] at e2
        rw [show (7 : Nat) = 3 + 4 from rfl, act_red4 (ht := ht)] at e2; rw [show (2 : Nat) = 0 + 2 from rfl, act_red2 (hs := hs)] at e2; exact Or.inr (Or.inr (Or.inl e2)))
      have d57 : code (act s t 1 1 x) ≠ code (act s t 3 1 x) := fun e => hx (by
        have e1 := congrArg (act s t 9 1) (hinj _ _ e)
        have e2 : act s t 10 2 x = act s t 12 2 x := by rw [act_comp hst, act_comp hst] at e1; exact e1
        rw [show act s t 12 2 x = x from act_id ht hs 3 1 x] at e2
        rw [show (10 : Nat) = 6 + 4 from rfl, act_red4 (ht := ht)] at e2; rw [show (6 : Nat) = 2 + 4 from rfl, act_red4 (ht := ht)] at e2; rw [show (2 : Nat) = 0 + 2 from rfl, act_red2 (hs := hs)] at e2; exact Or.inr (Or.inl e2))
      have d67 : code (act s t 2 1 x) ≠ code (act s t 3 1 x) := fun e => hx (by
        have e1 := congrArg (act s t 9 1) (hinj _ _ e)
        have e2 : act s t 11 2 x = act s t 12 2 x := by rw [act_comp hst, act_comp hst] at e1; exact e1
        rw [show act s t 12 2 x = x from act_id ht hs 3 1 x] at e2
        rw [show (11 : Nat) = 7 + 4 from rfl, act_red4 (ht := ht)] at e2; rw [show (7 : Nat) = 3 + 4 from rfl, act_red4 (ht := ht)] at e2; rw [show (2 : Nat) = 0 + 2 from rfl, act_red2 (hs := hs)] at e2; exact Or.inr (Or.inr (Or.inl e2)))
      have hm := one_min8 _ _ _ _ _ _ _ _ d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67
      generalize m8 (code (act s t 0 0 x)) (code (act s t 1 0 x)) (code (act s t 2 0 x)) (code (act s t 3 0 x)) (code (act s t 0 1 x)) (code (act s t 1 1 x)) (code (act s t 2 1 x)) (code (act s t 3 1 x)) = μ at hm ⊢
      calc H x = H x * (eqI (code (act s t 0 0 x)) (μ) + eqI (code (act s t 1 0 x)) (μ) + eqI (code (act s t 2 0 x)) (μ) + eqI (code (act s t 3 0 x)) (μ) + eqI (code (act s t 0 1 x)) (μ) + eqI (code (act s t 1 1 x)) (μ) + eqI (code (act s t 2 1 x)) (μ) + eqI (code (act s t 3 1 x)) (μ)) := by rw [hm]; lib_int
        _ = _ := by lib_int
  have q1 : sumK LibInt.intR (fun x => H x * Lf (act s t 1 0 x)) els = sumK LibInt.intR (fun x => H x * Lf x) els := by
    refine Eq.trans ?_ (FiniteRecChain.reindex LibInt.intR els hc (act s t 1 0) (act s t 3 0)
      (fun y => by rw [act_comp hst]; exact act_id ht hs 1 0 y) (fun y => by rw [act_comp hst]; exact act_id ht hs 1 0 y) (fun y => H y * Lf y))
    exact sumK_ext LibInt.intR _ _ (fun x => by show H x * Lf (act s t 1 0 x) = H (act s t 1 0 x) * Lf (act s t 1 0 x); rw [hHact]) _
  have q2 : sumK LibInt.intR (fun x => H x * Lf (act s t 2 0 x)) els = sumK LibInt.intR (fun x => H x * Lf x) els := by
    refine Eq.trans ?_ (FiniteRecChain.reindex LibInt.intR els hc (act s t 2 0) (act s t 6 0)
      (fun y => by rw [act_comp hst]; exact act_id ht hs 2 0 y) (fun y => by rw [act_comp hst]; exact act_id ht hs 2 0 y) (fun y => H y * Lf y))
    exact sumK_ext LibInt.intR _ _ (fun x => by show H x * Lf (act s t 2 0 x) = H (act s t 2 0 x) * Lf (act s t 2 0 x); rw [hHact]) _
  have q3 : sumK LibInt.intR (fun x => H x * Lf (act s t 3 0 x)) els = sumK LibInt.intR (fun x => H x * Lf x) els := by
    refine Eq.trans ?_ (FiniteRecChain.reindex LibInt.intR els hc (act s t 3 0) (act s t 9 0)
      (fun y => by rw [act_comp hst]; exact act_id ht hs 3 0 y) (fun y => by rw [act_comp hst]; exact act_id ht hs 3 0 y) (fun y => H y * Lf y))
    exact sumK_ext LibInt.intR _ _ (fun x => by show H x * Lf (act s t 3 0 x) = H (act s t 3 0 x) * Lf (act s t 3 0 x); rw [hHact]) _
  have q4 : sumK LibInt.intR (fun x => H x * Lf (act s t 0 1 x)) els = sumK LibInt.intR (fun x => H x * Lf x) els := by
    refine Eq.trans ?_ (FiniteRecChain.reindex LibInt.intR els hc (act s t 0 1) (act s t 0 1)
      (fun y => by rw [act_comp hst]; exact act_id ht hs 0 1 y) (fun y => by rw [act_comp hst]; exact act_id ht hs 0 1 y) (fun y => H y * Lf y))
    exact sumK_ext LibInt.intR _ _ (fun x => by show H x * Lf (act s t 0 1 x) = H (act s t 0 1 x) * Lf (act s t 0 1 x); rw [hHact]) _
  have q5 : sumK LibInt.intR (fun x => H x * Lf (act s t 1 1 x)) els = sumK LibInt.intR (fun x => H x * Lf x) els := by
    refine Eq.trans ?_ (FiniteRecChain.reindex LibInt.intR els hc (act s t 1 1) (act s t 3 1)
      (fun y => by rw [act_comp hst]; exact act_id ht hs 1 1 y) (fun y => by rw [act_comp hst]; exact act_id ht hs 1 1 y) (fun y => H y * Lf y))
    exact sumK_ext LibInt.intR _ _ (fun x => by show H x * Lf (act s t 1 1 x) = H (act s t 1 1 x) * Lf (act s t 1 1 x); rw [hHact]) _
  have q6 : sumK LibInt.intR (fun x => H x * Lf (act s t 2 1 x)) els = sumK LibInt.intR (fun x => H x * Lf x) els := by
    refine Eq.trans ?_ (FiniteRecChain.reindex LibInt.intR els hc (act s t 2 1) (act s t 6 1)
      (fun y => by rw [act_comp hst]; exact act_id ht hs 2 1 y) (fun y => by rw [act_comp hst]; exact act_id ht hs 2 1 y) (fun y => H y * Lf y))
    exact sumK_ext LibInt.intR _ _ (fun x => by show H x * Lf (act s t 2 1 x) = H (act s t 2 1 x) * Lf (act s t 2 1 x); rw [hHact]) _
  have q7 : sumK LibInt.intR (fun x => H x * Lf (act s t 3 1 x)) els = sumK LibInt.intR (fun x => H x * Lf x) els := by
    refine Eq.trans ?_ (FiniteRecChain.reindex LibInt.intR els hc (act s t 3 1) (act s t 9 1)
      (fun y => by rw [act_comp hst]; exact act_id ht hs 3 1 y) (fun y => by rw [act_comp hst]; exact act_id ht hs 3 1 y) (fun y => H y * Lf y))
    exact sumK_ext LibInt.intR _ _ (fun x => by show H x * Lf (act s t 3 1 x) = H (act s t 3 1 x) * Lf (act s t 3 1 x); rw [hHact]) _
  have q0 : sumK LibInt.intR (fun x => H x * Lf (act s t 0 0 x)) els = sumK LibInt.intR (fun x => H x * Lf x) els := rfl
  rw [sumK_ext LibInt.intR _ _ hpt, QuadDiagonal.sI_add, QuadDiagonal.sI_add, QuadDiagonal.sI_add, QuadDiagonal.sI_add,
    QuadDiagonal.sI_add, QuadDiagonal.sI_add, QuadDiagonal.sI_add, q0, q1, q2, q3, q4, q5, q6, q7]
  show _ = 8 * sumK LibInt.intR (fun x => H x * Lf x) els
  generalize sumK LibInt.intR (fun x => H x * Lf x) els = T
  lib_int


end General

end Orbit42

#print axioms Orbit42.tp_add
#print axioms Orbit42.act_comp
#print axioms Orbit42.act_id
#print axioms Orbit42.one_min8
#print axioms Orbit42.M_t
#print axioms Orbit42.M_s
#print axioms Orbit42.orbit42
