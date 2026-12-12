/-
  stmt/clay/MPIdent — T45C-c3: the congruence axiom of HaarOK SU2 haarSU2 (haar_congr): polynomials equal as functions
  on Q^n have the same Haar integral.  Tool: the identity theorem for coefficient functionals (ident): if F vanishes
  at every rational point and has variables below k, then Σ_{(c, m) ∈ F} c · φ(counts of variables 0..k-1 in m) = 0
  for every weight φ.  Induction on k: split F by the power j of x_k (partJ), the values at x_k = t form a polynomial
  in t that vanishes everywhere, so every part vanishes (LibPoly.allZ_of_roots over Q at the points 0, 1, ..., n-1).
  Lean 4 core only, no axioms.
-/
import stmt.clay.HaarSU2
import stmt.clay.GaugeGrpLem
import stmt.clay.AltFact
import lib.Poly
import lib.RatField

namespace Open.YangMillsC.MPIdent

open LibRat Open.YangMills Open.YangMillsC LibRing Open.YangMillsC.Lem Open.YangMillsC.AltFact

/-! ## coefficient functionals and sums -/

/-- the functional Σ c · ψ(m) over the terms (c, m) -/
def TL (ψ : List Nat → Q) : MP → Q
  | [] => zeroQ
  | (c, m) :: r => addQ (mulQ c (ψ m)) (TL ψ r)

def rmv (k : Nat) : List Nat → List Nat
  | [] => []
  | v :: m => cond (Nat.beq v k) (rmv k m) (v :: rmv k m)

/-- the terms whose power of x_k is j, with x_k removed -/
def partJ (k j : Nat) : MP → MP
  | [] => []
  | (c, m) :: r => cond (Nat.beq (cntN k m) j) ((c, rmv k m) :: partJ k j r) (partJ k j r)

def pw (x : Q) : Nat → Q
  | 0 => oneQ
  | n + 1 => mulQ x (pw x n)

/-- Σ_{j < n} g j -/
def sumJ (g : Nat → Q) : Nat → Q
  | 0 => zeroQ
  | n + 1 => addQ (sumJ g n) (g n)

theorem zadd : ∀ n : Nat, 0 + n = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (zadd n)

theorem one_add : ∀ n : Nat, 1 + n = n + 1
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (one_add n)

theorem beq_self : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beq_self n

theorem beq_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true e) h

theorem ne_of_lt' {a b : Nat} (h : a < b) : a ≠ b := fun e => by rw [e] at h; exact Nat.lt_irrefl b h

theorem le_cases {i n : Nat} (h : i ≤ n) : i = n ∨ i < n := by
  cases h with
  | refl => exact Or.inl rfl
  | step h => exact Or.inr (Nat.lt_succ_of_le h)

theorem mem_or {α : Type} {f a : α} {l : List α} (h : f ∈ a :: l) : f = a ∨ f ∈ l := by
  cases h with
  | head => exact Or.inl rfl
  | tail _ h => exact Or.inr h

theorem mem_app_or {α : Type} {x : α} : ∀ {l1 l2 : List α}, x ∈ l1 ++ l2 → x ∈ l1 ∨ x ∈ l2
  | [], _, h => Or.inr h
  | _ :: l1, _, h => by
    rcases mem_or h with e | h
    · exact Or.inl (e ▸ List.Mem.head _)
    · rcases mem_app_or h with h | h
      · exact Or.inl (List.Mem.tail _ h)
      · exact Or.inr h

theorem sum_congr {g h : Nat → Q} (e : ∀ j, g j = h j) : ∀ n, sumJ g n = sumJ h n
  | 0 => rfl
  | n + 1 => by show ratR.add (sumJ g n) (g n) = ratR.add (sumJ h n) (h n); rw [sum_congr e n, e n]

theorem sum_zero {g : Nat → Q} : ∀ n, (∀ j, j < n → g j = zeroQ) → sumJ g n = zeroQ
  | 0, _ => rfl
  | n + 1, h => by
    show ratR.add (sumJ g n) (g n) = ratR.zero
    rw [sum_zero n (fun j hj => h j (Nat.lt_succ_of_lt hj)), h n (Nat.lt_succ_self n)]
    show ratR.add ratR.zero ratR.zero = ratR.zero; lib_ring

theorem sum_add (g h : Nat → Q) : ∀ n, sumJ (fun j => addQ (g j) (h j)) n = addQ (sumJ g n) (sumJ h n)
  | 0 => by show ratR.zero = ratR.add ratR.zero ratR.zero; lib_ring
  | n + 1 => by
    show ratR.add (sumJ (fun j => addQ (g j) (h j)) n) (ratR.add (g n) (h n)) =
      ratR.add (ratR.add (sumJ g n) (g n)) (ratR.add (sumJ h n) (h n))
    rw [sum_add g h n]
    show ratR.add (ratR.add (sumJ g n) (sumJ h n)) (ratR.add (g n) (h n)) = _
    lib_ring

theorem sum_mul (x : Q) (g : Nat → Q) : ∀ n, sumJ (fun j => mulQ x (g j)) n = mulQ x (sumJ g n)
  | 0 => by show ratR.zero = ratR.mul x ratR.zero; lib_ring
  | n + 1 => by
    show ratR.add (sumJ (fun j => mulQ x (g j)) n) (ratR.mul x (g n)) = ratR.mul x (ratR.add (sumJ g n) (g n))
    rw [sum_mul x g n]
    show ratR.add (ratR.mul x (sumJ g n)) (ratR.mul x (g n)) = _
    lib_ring

theorem sum_shift (g : Nat → Q) : ∀ n, sumJ g (n + 1) = addQ (g 0) (sumJ (fun j => g (j + 1)) n)
  | 0 => by show ratR.add ratR.zero (g 0) = ratR.add (g 0) ratR.zero; lib_ring
  | n + 1 => by
    show ratR.add (sumJ g (n + 1)) (g (n + 1)) = ratR.add (g 0) (ratR.add (sumJ (fun j => g (j + 1)) n) (g (n + 1)))
    rw [sum_shift g n]
    show ratR.add (ratR.add (g 0) (sumJ (fun j => g (j + 1)) n)) (g (n + 1)) = _
    lib_ring

theorem sum_delta0 (j0 : Nat) (X : Nat → Q) : ∀ n, n ≤ j0 → sumJ (fun j => cond (Nat.beq j0 j) (X j) zeroQ) n = zeroQ :=
  fun n hn => sum_zero n (fun j hj => by
    have e : Nat.beq j0 j = false := beq_ne (fun e => ne_of_lt' (Nat.lt_of_lt_of_le hj hn) e.symm)
    show cond (Nat.beq j0 j) (X j) zeroQ = zeroQ
    rw [e]; rfl)

theorem sum_delta (j0 : Nat) (X : Nat → Q) : ∀ n, j0 < n → sumJ (fun j => cond (Nat.beq j0 j) (X j) zeroQ) n = X j0
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    show ratR.add (sumJ (fun j => cond (Nat.beq j0 j) (X j) zeroQ) n) (cond (Nat.beq j0 n) (X n) zeroQ) = X j0
    rcases le_cases (Nat.le_of_lt_succ h) with e | h'
    · rw [sum_delta0 j0 X n (Nat.le_of_eq e.symm), e, beq_self]
      show ratR.add ratR.zero (X n) = X n; lib_ring
    · rw [sum_delta j0 X n h', beq_ne (ne_of_lt' h')]
      show ratR.add (X j0) ratR.zero = X j0; lib_ring

/-! ## the partition by the power of x_k -/

theorem TL_part_cons (k j : Nat) (ψ' : List Nat → Q) (c : Q) (m : List Nat) (r : MP) :
    TL ψ' (partJ k j ((c, m) :: r)) = addQ (cond (Nat.beq (cntN k m) j) (mulQ c (ψ' (rmv k m))) zeroQ) (TL ψ' (partJ k j r)) := by
  show TL ψ' (cond (Nat.beq (cntN k m) j) ((c, rmv k m) :: partJ k j r) (partJ k j r)) = _
  cases Nat.beq (cntN k m) j with
  | true => rfl
  | false => show TL ψ' (partJ k j r) = ratR.add ratR.zero (TL ψ' (partJ k j r)); lib_ring

theorem TL_part (k : Nat) (ψ : List Nat → Q) (ψ' : Nat → List Nat → Q) (hψ : ∀ m, ψ m = ψ' (cntN k m) (rmv k m))
    (n : Nat) : ∀ F : MP, (∀ t, t ∈ F → cntN k t.2 < n) → TL ψ F = sumJ (fun j => TL (ψ' j) (partJ k j F)) n
  | [], _ => (sum_zero (g := fun j => TL (ψ' j) (partJ k j [])) n (fun _ _ => rfl)).symm
  | (c, m) :: r, hF => by
    have ih := TL_part k ψ ψ' hψ n r (fun t ht => hF t (List.Mem.tail _ ht))
    have hm : cntN k m < n := hF (c, m) (List.Mem.head _)
    calc TL ψ ((c, m) :: r) = addQ (mulQ c (ψ' (cntN k m) (rmv k m))) (TL ψ r) := by
          show ratR.add (ratR.mul c (ψ m)) (TL ψ r) = _; rw [hψ]; try rfl
      _ = addQ (sumJ (fun j => cond (Nat.beq (cntN k m) j) (mulQ c (ψ' j (rmv k m))) zeroQ) n)
            (sumJ (fun j => TL (ψ' j) (partJ k j r)) n) := by
          rw [sum_delta (cntN k m) (fun j => mulQ c (ψ' j (rmv k m))) n hm, ih]
      _ = sumJ (fun j => TL (ψ' j) (partJ k j ((c, m) :: r))) n := by
          rw [← sum_add]
          exact sum_congr (fun j => (TL_part_cons k j (ψ' j) c m r).symm) n

theorem TL_scale (x : Q) (ψ : List Nat → Q) : ∀ G : MP, TL (fun m => mulQ x (ψ m)) G = mulQ x (TL ψ G)
  | [] => by show ratR.zero = ratR.mul x ratR.zero; lib_ring
  | (c, m) :: r => by
    show ratR.add (ratR.mul c (ratR.mul x (ψ m))) (TL (fun m => mulQ x (ψ m)) r) = ratR.mul x (ratR.add (ratR.mul c (ψ m)) (TL ψ r))
    rw [TL_scale x ψ r]
    show ratR.add (ratR.mul c (ratR.mul x (ψ m))) (ratR.mul x (TL ψ r)) = _
    lib_ring

theorem TL_app (ψ : List Nat → Q) : ∀ (p q : MP), TL ψ (p ++ q) = addQ (TL ψ p) (TL ψ q)
  | [], q => by show TL ψ q = ratR.add ratR.zero (TL ψ q); lib_ring
  | (c, m) :: r, q => by
    show ratR.add (ratR.mul c (ψ m)) (TL ψ (r ++ q)) = ratR.add (ratR.add (ratR.mul c (ψ m)) (TL ψ r)) (TL ψ q)
    rw [TL_app ψ r q]
    show ratR.add (ratR.mul c (ψ m)) (ratR.add (TL ψ r) (TL ψ q)) = _
    lib_ring

theorem TL_sc (ψ : List Nat → Q) (d : Q) : ∀ (p : MP), TL ψ (mpScale d [] p) = mulQ d (TL ψ p)
  | [] => by show ratR.zero = ratR.mul d ratR.zero; lib_ring
  | (c, m) :: r => by
    show ratR.add (ratR.mul (ratR.mul d c) (ψ m)) (TL ψ (mpScale d [] r)) = ratR.mul d (ratR.add (ratR.mul c (ψ m)) (TL ψ r))
    rw [TL_sc ψ d r]
    show ratR.add (ratR.mul (ratR.mul d c) (ψ m)) (ratR.mul d (TL ψ r)) = _
    lib_ring

theorem evP_TL (ρ : Nat → Q) : ∀ F : MP, evP ρ F = TL (evMono ρ) F
  | [] => rfl
  | (c, m) :: r => by
    show addQ (mulQ c (evMono ρ m)) (evP ρ r) = addQ (mulQ c (evMono ρ m)) (TL (evMono ρ) r)
    rw [evP_TL ρ r]

theorem pw_one_add (x : Q) (n : Nat) : pw x (1 + n) = mulQ x (pw x n) := by rw [one_add]; rfl

theorem ev_rmv (ρ : Nat → Q) (k : Nat) : ∀ m, evMono ρ m = mulQ (pw (ρ k) (cntN k m)) (evMono ρ (rmv k m))
  | [] => by show ratR.one = ratR.mul ratR.one ratR.one; lib_ring
  | v :: m => by
    show ratR.mul (ρ v) (evMono ρ m) =
      ratR.mul (pw (ρ k) (cond (Nat.beq v k) 1 0 + cntN k m)) (evMono ρ (cond (Nat.beq v k) (rmv k m) (v :: rmv k m)))
    cases hb : Nat.beq v k with
    | true =>
      have e : v = k := Nat.eq_of_beq_eq_true hb
      rw [ev_rmv ρ k m, e]
      show ratR.mul (ρ k) (ratR.mul (pw (ρ k) (cntN k m)) (evMono ρ (rmv k m))) =
        ratR.mul (pw (ρ k) (1 + cntN k m)) (evMono ρ (rmv k m))
      rw [pw_one_add]
      show _ = ratR.mul (ratR.mul (ρ k) (pw (ρ k) (cntN k m))) (evMono ρ (rmv k m))
      lib_ring
    | false =>
      rw [ev_rmv ρ k m]
      show ratR.mul (ρ v) (ratR.mul (pw (ρ k) (cntN k m)) (evMono ρ (rmv k m))) =
        ratR.mul (pw (ρ k) (0 + cntN k m)) (ratR.mul (ρ v) (evMono ρ (rmv k m)))
      rw [zadd]; lib_ring

/-! ## the univariate step -/

def coefL (a : Nat → Q) : Nat → List Q
  | 0 => []
  | n + 1 => a 0 :: coefL (fun j => a (j + 1)) n

def ptsQ : Nat → List Q
  | 0 => []
  | n + 1 => qN n :: ptsQ n

theorem len_coefL : ∀ (n : Nat) (a : Nat → Q), (coefL a n).length = n
  | 0, _ => rfl
  | n + 1, a => congrArg Nat.succ (len_coefL n (fun j => a (j + 1)))

theorem len_pts : ∀ n, (ptsQ n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (len_pts n)

theorem horner : ∀ (n : Nat) (a : Nat → Q) (t : Q), LibPoly.ev ratR (coefL a n) t = sumJ (fun j => mulQ (pw t j) (a j)) n
  | 0, _, _ => rfl
  | n + 1, a, t => by
    rw [sum_shift]
    show ratR.add (a 0) (ratR.mul t (LibPoly.ev ratR (coefL (fun j => a (j + 1)) n) t)) =
      ratR.add (ratR.mul ratR.one (a 0)) (sumJ (fun j => mulQ (mulQ t (pw t j)) (a (j + 1))) n)
    rw [horner n (fun j => a (j + 1)) t,
      sum_congr (g := fun j => mulQ (mulQ t (pw t j)) (a (j + 1))) (h := fun j => mulQ t (mulQ (pw t j) (a (j + 1))))
        (fun j => by show ratR.mul (ratR.mul t (pw t j)) (a (j + 1)) = ratR.mul t (ratR.mul (pw t j) (a (j + 1))); lib_ring) n,
      sum_mul t (fun j => mulQ (pw t j) (a (j + 1))) n]
    show _ = ratR.add (ratR.mul ratR.one (a 0)) (ratR.mul t (sumJ (fun j => mulQ (pw t j) (a (j + 1))) n))
    lib_ring

theorem allz_get : ∀ (n : Nat) (a : Nat → Q), LibPoly.AllZ ratR (coefL a n) → ∀ j, j < n → a j = zeroQ
  | 0, _, _, j, h => absurd h (Nat.not_lt_zero j)
  | n + 1, a, h, j, hj => by
    have h' : a 0 = ratR.zero ∧ LibPoly.AllZ ratR (coefL (fun j => a (j + 1)) n) := h
    cases j with
    | zero => exact h'.1
    | succ j => exact allz_get n (fun j => a (j + 1)) h'.2 j (Nat.lt_of_succ_lt_succ hj)

theorem lt_ex : ∀ (i n : Nat), i < n → ∃ d, n = i + d + 1
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | i, n + 1, h => by
    rcases le_cases (Nat.le_of_lt_succ h) with e | h'
    · exact ⟨0, by rw [e] <;> rfl⟩
    · obtain ⟨d, hd⟩ := lt_ex i n h'
      exact ⟨d + 1, by rw [hd] <;> rfl⟩

theorem qN_ne_lt {i n : Nat} (h : i < n) : qN i ≠ qN n := fun e => by
  obtain ⟨d, hd⟩ := lt_ex i n h
  rw [hd, show i + d + 1 = i + (d + 1) from rfl, qN_add] at e
  have z : qN (d + 1) = ratR.zero := by
    calc qN (d + 1) = ratR.add (ratR.add (qN i) (qN (d + 1))) (ratR.neg (qN i)) := by lib_ring
      _ = ratR.add (qN i) (ratR.neg (qN i)) := by rw [← e]
      _ = ratR.zero := by lib_ring
  exact qN_ne d z

theorem mem_pts : ∀ (n : Nat) (b : Q), b ∈ ptsQ n → ∃ i, i < n ∧ b = qN i
  | 0, _, h => nomatch h
  | n + 1, b, h => by
    rcases mem_or h with e | h
    · exact ⟨n, Nat.lt_succ_self n, e⟩
    · obtain ⟨i, hi, e⟩ := mem_pts n b h
      exact ⟨i, Nat.lt_succ_of_lt hi, e⟩

theorem dist_pts : ∀ n, LibPoly.Dist (ptsQ n)
  | 0 => trivial
  | n + 1 => by
    show (∀ b, b ∈ ptsQ n → b ≠ qN n) ∧ LibPoly.Dist (ptsQ n)
    exact ⟨fun b hb => by
      obtain ⟨i, hi, e⟩ := mem_pts n b hb
      rw [e]; exact qN_ne_lt hi, dist_pts n⟩

/-- a polynomial in one variable that vanishes everywhere on Q has zero coefficients -/
theorem uni (a : Nat → Q) (n : Nat) (h : ∀ t, sumJ (fun j => mulQ (pw t j) (a j)) n = zeroQ) : ∀ j, j < n → a j = zeroQ := by
  have az : LibPoly.AllZ ratR (coefL a n) :=
    LibPoly.allZ_of_roots ratR rat_noZD (ptsQ n) (coefL a n) (dist_pts n)
      (by rw [len_coefL, len_pts]; exact Nat.le_refl n) (fun x _ => by rw [horner]; exact h x)
  exact allz_get n a az

/-! ## variables -/

def VarsLt (k : Nat) (F : MP) : Prop := ∀ t, t ∈ F → ∀ v, v ∈ t.2 → v < k

def cv : Nat → List Nat → List Nat
  | 0, _ => []
  | k + 1, m => cv k m ++ [cntN k m]

theorem mem_rmv (k v : Nat) : ∀ m, v ∈ rmv k m → v ∈ m ∧ Nat.beq v k = false
  | [], h => nomatch h
  | w :: m, h => by
    have h' : v ∈ cond (Nat.beq w k) (rmv k m) (w :: rmv k m) := h
    cases hb : Nat.beq w k with
    | true =>
      rw [hb] at h'
      have r := mem_rmv k v m h'
      exact ⟨List.Mem.tail _ r.1, r.2⟩
    | false =>
      rw [hb] at h'
      rcases mem_or h' with e | h''
      · rw [e]; exact ⟨List.Mem.head _, hb⟩
      · have r := mem_rmv k v m h''
        exact ⟨List.Mem.tail _ r.1, r.2⟩

theorem mem_partJ (k j : Nat) : ∀ (F : MP) (t : Q × List Nat), t ∈ partJ k j F → ∃ c m, (c, m) ∈ F ∧ t = (c, rmv k m)
  | [], _, h => nomatch h
  | (c, m) :: r, t, h => by
    have h' : t ∈ cond (Nat.beq (cntN k m) j) ((c, rmv k m) :: partJ k j r) (partJ k j r) := h
    cases hb : Nat.beq (cntN k m) j with
    | true =>
      rw [hb] at h'
      rcases mem_or h' with e | h''
      · exact ⟨c, m, List.Mem.head _, e⟩
      · obtain ⟨c', m', hm, e⟩ := mem_partJ k j r t h''
        exact ⟨c', m', List.Mem.tail _ hm, e⟩
    | false =>
      rw [hb] at h'
      obtain ⟨c', m', hm, e⟩ := mem_partJ k j r t h'
      exact ⟨c', m', List.Mem.tail _ hm, e⟩

theorem vl_part {k : Nat} {F : MP} (hF : VarsLt (k + 1) F) (j : Nat) : VarsLt k (partJ k j F) := fun t ht v hv => by
  obtain ⟨c, m, hm, e⟩ := mem_partJ k j F t ht
  rw [e] at hv
  have r := mem_rmv k v m hv
  have hv1 : v < k + 1 := hF (c, m) hm v r.1
  rcases le_cases (Nat.le_of_lt_succ hv1) with e' | h'
  · rw [e', beq_self] at r; exact absurd r.2 (by decide)
  · exact h'

theorem beq_symm_f {a b : Nat} (h : Nat.beq a b = false) : Nat.beq b a = false :=
  beq_ne (fun e => by rw [e, beq_self] at h; exact nomatch h)

theorem cnt_rmv (c k : Nat) (h : Nat.beq c k = false) : ∀ m, cntN c (rmv k m) = cntN c m
  | [] => rfl
  | v :: m => by
    show cntN c (cond (Nat.beq v k) (rmv k m) (v :: rmv k m)) = cond (Nat.beq v c) 1 0 + cntN c m
    cases hb : Nat.beq v k with
    | true =>
      have e : v = k := Nat.eq_of_beq_eq_true hb
      show cntN c (rmv k m) = cond (Nat.beq v c) 1 0 + cntN c m
      rw [e, beq_symm_f h, cnt_rmv c k h m]
      exact (zadd _).symm
    | false =>
      show cond (Nat.beq v c) 1 0 + cntN c (rmv k m) = _
      rw [cnt_rmv c k h m]

theorem cv_rmv (k : Nat) (m : List Nat) : ∀ i, i ≤ k → cv i (rmv k m) = cv i m
  | 0, _ => rfl
  | i + 1, h => by
    show cv i (rmv k m) ++ [cntN i (rmv k m)] = cv i m ++ [cntN i m]
    rw [cv_rmv k m i (Nat.le_of_succ_le h), cnt_rmv i k (beq_ne (ne_of_lt' h)) m]

theorem ev_agree {k : Nat} {ρ1 ρ2 : Nat → Q} (hρ : ∀ v, v < k → ρ1 v = ρ2 v) :
    ∀ m : List Nat, (∀ v, v ∈ m → v < k) → evMono ρ1 m = evMono ρ2 m
  | [], _ => rfl
  | v :: m, h => by
    show ratR.mul (ρ1 v) (evMono ρ1 m) = ratR.mul (ρ2 v) (evMono ρ2 m)
    rw [hρ v (h v (List.Mem.head _)), ev_agree hρ m (fun w hw => h w (List.Mem.tail _ hw))]

theorem evP_agree {k : Nat} {ρ1 ρ2 : Nat → Q} (hρ : ∀ v, v < k → ρ1 v = ρ2 v) :
    ∀ F : MP, VarsLt k F → evP ρ1 F = evP ρ2 F
  | [], _ => rfl
  | (c, m) :: r, hF => by
    show addQ (mulQ c (evMono ρ1 m)) (evP ρ1 r) = addQ (mulQ c (evMono ρ2 m)) (evP ρ2 r)
    rw [ev_agree hρ m (hF (c, m) (List.Mem.head _)), evP_agree hρ r (fun t ht => hF t (List.Mem.tail _ ht))]

def lenSum : MP → Nat
  | [] => 0
  | (_, m) :: r => m.length + lenSum r

theorem cnt_le (k : Nat) : ∀ m : List Nat, cntN k m ≤ m.length
  | [] => Nat.le_refl 0
  | v :: m => by
    show cond (Nat.beq v k) 1 0 + cntN k m ≤ m.length + 1
    cases Nat.beq v k with
    | true => show 1 + cntN k m ≤ m.length + 1; rw [one_add]; exact Nat.succ_le_succ (cnt_le k m)
    | false => show 0 + cntN k m ≤ m.length + 1; rw [zadd]; exact Nat.le_succ_of_le (cnt_le k m)

theorem len_le : ∀ (F : MP) (t : Q × List Nat), t ∈ F → t.2.length ≤ lenSum F
  | [], _, h => nomatch h
  | (c, m) :: r, t, h => by
    rcases mem_or h with e | h
    · rw [e]; exact Nat.le_add_right _ _
    · exact Nat.le_trans (len_le r t h) (Nat.le_add_left _ _)

/-! ## the identity theorem -/

theorem TL_const (x : Q) : ∀ F : MP, TL (fun _ => x) F = mulQ x (TL (fun _ => oneQ) F)
  | [] => by show ratR.zero = ratR.mul x ratR.zero; lib_ring
  | (c, m) :: r => by
    show ratR.add (ratR.mul c x) (TL (fun _ => x) r) = ratR.mul x (ratR.add (ratR.mul c ratR.one) (TL (fun _ => oneQ) r))
    rw [TL_const x r]
    show ratR.add (ratR.mul c x) (ratR.mul x (TL (fun _ => oneQ) r)) = _
    lib_ring

theorem base (F : MP) (hF : VarsLt 0 F) (ρ : Nat → Q) : evP ρ F = TL (fun _ => oneQ) F := by
  induction F with
  | nil => rfl
  | cons t r ih =>
    obtain ⟨c, m⟩ := t
    have hm : m = [] := by
      cases m with
      | nil => rfl
      | cons v m => exact absurd (hF (c, v :: m) (List.Mem.head _) v (List.Mem.head _)) (Nat.not_lt_zero v)
    rw [hm]
    show addQ (mulQ c oneQ) (evP ρ r) = addQ (mulQ c oneQ) (TL (fun _ => oneQ) r)
    rw [ih (fun t ht => hF t (List.Mem.tail _ ht))]

theorem ident : ∀ (k : Nat) (F : MP), VarsLt k F → (∀ ρ, evP ρ F = zeroQ) →
    ∀ φ : List Nat → Q, TL (fun m => φ (cv k m)) F = zeroQ
  | 0, F, hF, hz, φ => by
    have e1 : TL (fun m => φ (cv 0 m)) F = mulQ (φ []) (TL (fun _ => oneQ) F) := TL_const (φ []) F
    rw [e1, ← base F hF (fun _ => zeroQ), hz]
    show ratR.mul (φ []) ratR.zero = ratR.zero; lib_ring
  | k + 1, F, hF, hz, φ => by
    have hn : ∀ t, t ∈ F → cntN k t.2 < lenSum F + 1 := fun t ht =>
      Nat.lt_succ_of_le (Nat.le_trans (cnt_le k t.2) (len_le F t ht))
    -- every part vanishes everywhere
    have hp : ∀ j, j < lenSum F + 1 → ∀ ρ, evP ρ (partJ k j F) = zeroQ := fun j hj ρ => by
      have hall : ∀ t : Q, sumJ (fun j => mulQ (pw t j) (evP ρ (partJ k j F))) (lenSum F + 1) = zeroQ := fun t => by
        let ρt : Nat → Q := fun v => cond (Nat.beq v k) t (ρ v)
        have hk : ρt k = t := by show cond (Nat.beq k k) t (ρ k) = t; rw [beq_self]; rfl
        have ag : ∀ v, v < k → ρt v = ρ v := fun v hv => by
          show cond (Nat.beq v k) t (ρ v) = ρ v; rw [beq_ne (ne_of_lt' hv)]; rfl
        rw [← hz ρt, evP_TL,
          TL_part k (evMono ρt) (fun j m => mulQ (pw (ρt k) j) (evMono ρt m)) (ev_rmv ρt k) (lenSum F + 1) F hn]
        refine sum_congr (fun j => ?_) _
        rw [TL_scale, ← evP_TL, hk, evP_agree ag _ (vl_part hF j)]
      exact uni _ _ hall j hj
    rw [TL_part k (fun m => φ (cv (k + 1) m)) (fun j m => φ (cv k m ++ [j]))
      (fun m => by show φ (cv k m ++ [cntN k m]) = φ (cv k (rmv k m) ++ [cntN k m]); rw [cv_rmv k m k (Nat.le_refl k)])
      (lenSum F + 1) F hn]
    exact sum_zero _ (fun j hj => ident k (partJ k j F) (vl_part hF j) (hp j hj) (fun l => φ (l ++ [j])))

/-! ## the congruence axiom for haarSU2 -/

def nth0 : List Nat → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, n + 1 => nth0 l n

def φ4 (l : List Nat) : Q := momS3 (nth0 l 0) (nth0 l 1) (nth0 l 2) (nth0 l 3)

theorem momP_TL : ∀ F : MP, momP F = TL (fun m => φ4 (cv 4 m)) F
  | [] => rfl
  | (c, m) :: r => by
    show addQ (mulQ c (momMono m)) (momP r) = addQ (mulQ c (momMono m)) (TL (fun m => φ4 (cv 4 m)) r)
    rw [momP_TL r]

theorem vl_app {k : Nat} {p q : MP} (hp : VarsLt k p) (hq : VarsLt k q) : VarsLt k (p ++ q) := fun t ht =>
  (mem_app_or ht).elim (hp t) (hq t)

theorem vl_scale {k : Nat} (c : Q) {m : List Nat} (hm : ∀ v, v ∈ m → v < k) :
    ∀ {p : MP}, VarsLt k p → VarsLt k (mpScale c m p)
  | [], _ => fun _ h => nomatch h
  | (d, n) :: r, hp => fun t ht v hv => by
    rcases mem_or ht with e | ht
    · rw [e] at hv
      exact (mem_app_or hv).elim (hm v) (hp (d, n) (List.Mem.head _) v)
    · exact vl_scale c hm (fun t ht => hp t (List.Mem.tail _ ht)) t ht v hv

theorem vl_mul {k : Nat} {q : MP} (hq : VarsLt k q) : ∀ {p : MP}, VarsLt k p → VarsLt k (mpMul p q)
  | [], _ => fun _ h => nomatch h
  | (c, m) :: r, hp => vl_app (vl_scale c (hp (c, m) (List.Mem.head _)) hq) (vl_mul hq (fun t ht => hp t (List.Mem.tail _ ht)))

theorem vl_C (k : Nat) (c : Q) : VarsLt k (mpC c) := fun t ht v hv => by
  rcases mem_or ht with e | ht
  · rw [e] at hv; exact nomatch hv
  · exact nomatch ht

theorem vl_V {k v : Nat} (h : v < k) : VarsLt k (mpV v) := fun t ht w hw => by
  rcases mem_or ht with e | ht
  · rw [e] at hw
    rcases mem_or hw with e' | hw
    · rw [e']; exact h
    · exact nomatch hw
  · exact nomatch ht

theorem vl_cond {k : Nat} {a b : MP} (ha : VarsLt k a) (hb : VarsLt k b) (c : Bool) : VarsLt k (cond c a b) := by
  cases c with
  | true => exact ha
  | false => exact hb

theorem vl_quat (v : Nat) : VarsLt 4 (quatSub v) := by
  unfold quatSub
  have v0 : VarsLt 4 (mpV 0) := vl_V (by decide)
  have v1 : VarsLt 4 (mpV 1) := vl_V (by decide)
  have v2 : VarsLt 4 (mpV 2) := vl_V (by decide)
  have v3 : VarsLt 4 (mpV 3) := vl_V (by decide)
  exact vl_cond v0 (vl_cond v1 (vl_cond v2 (vl_cond v3 (vl_cond (vl_scale _ (m := []) (fun _ h => nomatch h) v2)
    (vl_cond v3 (vl_cond v0 (vl_cond (vl_scale _ (m := []) (fun _ h => nomatch h) v1) (vl_C 4 zeroQ) _) _) _) _) _) _) _) _

theorem vl_substMono {k : Nat} {s : Nat → MP} (hs : ∀ v, VarsLt k (s v)) : ∀ m, VarsLt k (substMono s m)
  | [] => vl_C k oneQ
  | v :: m => vl_mul (vl_substMono hs m) (hs v)

theorem vl_subst {k : Nat} {s : Nat → MP} (hs : ∀ v, VarsLt k (s v)) : ∀ p, VarsLt k (subst s p)
  | [] => fun _ h => nomatch h
  | (c, m) :: r => vl_app (vl_scale c (m := []) (fun _ h => nomatch h) (vl_substMono hs m)) (vl_subst hs r)

/-- polynomials in the four quaternion coordinates that agree at every rational point have the same moments -/
theorem momP_peq (F G : MP) (hF : VarsLt 4 F) (hG : VarsLt 4 G) (h : ∀ ρ, evP ρ F = evP ρ G) : momP F = momP G := by
  have hz : ∀ ρ, evP ρ (F ++ mpNeg G) = zeroQ := fun ρ => by
    rw [show F ++ mpNeg G = mpAdd F (mpNeg G) from rfl, evP_add, evP_neg, h]
    show ratR.add (evP ρ G) (ratR.neg (evP ρ G)) = ratR.zero
    lib_ring
  have hv : VarsLt 4 (F ++ mpNeg G) := vl_app hF (vl_scale _ (m := []) (fun _ h => nomatch h) hG)
  have i := ident 4 _ hv hz φ4
  rw [TL_app, show mpNeg G = mpScale (negQ oneQ) [] G from rfl, TL_sc] at i
  have i' : ratR.add (TL (fun m => φ4 (cv 4 m)) F) (ratR.mul (ratR.neg ratR.one) (TL (fun m => φ4 (cv 4 m)) G)) = ratR.zero := i
  rw [momP_TL, momP_TL]
  calc TL (fun m => φ4 (cv 4 m)) F
      = ratR.add (ratR.add (TL (fun m => φ4 (cv 4 m)) F) (ratR.mul (ratR.neg ratR.one) (TL (fun m => φ4 (cv 4 m)) G)))
          (TL (fun m => φ4 (cv 4 m)) G) := by lib_ring
    _ = ratR.add ratR.zero (TL (fun m => φ4 (cv 4 m)) G) := by rw [i']
    _ = _ := by lib_ring

/-- **T45C-c3: the congruence axiom of HaarOK SU2 haarSU2** -/
theorem haar_congr : ∀ p q, OnlyX SU2.N p → OnlyX SU2.N q → PEq p q → haarSU2 p = haarSU2 q := fun p q _ _ h =>
  momP_peq _ _ (vl_subst vl_quat p) (vl_subst vl_quat q) (fun ρ => by rw [evP_subst, evP_subst]; exact h _)

end Open.YangMillsC.MPIdent

#print axioms Open.YangMillsC.MPIdent.zadd
#print axioms Open.YangMillsC.MPIdent.one_add
#print axioms Open.YangMillsC.MPIdent.beq_self
#print axioms Open.YangMillsC.MPIdent.beq_ne
#print axioms Open.YangMillsC.MPIdent.ne_of_lt'
#print axioms Open.YangMillsC.MPIdent.le_cases
#print axioms Open.YangMillsC.MPIdent.mem_or
#print axioms Open.YangMillsC.MPIdent.mem_app_or
#print axioms Open.YangMillsC.MPIdent.sum_congr
#print axioms Open.YangMillsC.MPIdent.sum_zero
#print axioms Open.YangMillsC.MPIdent.sum_add
#print axioms Open.YangMillsC.MPIdent.sum_mul
#print axioms Open.YangMillsC.MPIdent.sum_shift
#print axioms Open.YangMillsC.MPIdent.sum_delta0
#print axioms Open.YangMillsC.MPIdent.sum_delta
#print axioms Open.YangMillsC.MPIdent.TL_part_cons
#print axioms Open.YangMillsC.MPIdent.TL_part
#print axioms Open.YangMillsC.MPIdent.TL_scale
#print axioms Open.YangMillsC.MPIdent.TL_app
#print axioms Open.YangMillsC.MPIdent.TL_sc
#print axioms Open.YangMillsC.MPIdent.evP_TL
#print axioms Open.YangMillsC.MPIdent.pw_one_add
#print axioms Open.YangMillsC.MPIdent.ev_rmv
#print axioms Open.YangMillsC.MPIdent.len_coefL
#print axioms Open.YangMillsC.MPIdent.len_pts
#print axioms Open.YangMillsC.MPIdent.horner
#print axioms Open.YangMillsC.MPIdent.allz_get
#print axioms Open.YangMillsC.MPIdent.lt_ex
#print axioms Open.YangMillsC.MPIdent.qN_ne_lt
#print axioms Open.YangMillsC.MPIdent.mem_pts
#print axioms Open.YangMillsC.MPIdent.dist_pts
#print axioms Open.YangMillsC.MPIdent.uni
#print axioms Open.YangMillsC.MPIdent.mem_rmv
#print axioms Open.YangMillsC.MPIdent.mem_partJ
#print axioms Open.YangMillsC.MPIdent.vl_part
#print axioms Open.YangMillsC.MPIdent.beq_symm_f
#print axioms Open.YangMillsC.MPIdent.cnt_rmv
#print axioms Open.YangMillsC.MPIdent.cv_rmv
#print axioms Open.YangMillsC.MPIdent.ev_agree
#print axioms Open.YangMillsC.MPIdent.evP_agree
#print axioms Open.YangMillsC.MPIdent.cnt_le
#print axioms Open.YangMillsC.MPIdent.len_le
#print axioms Open.YangMillsC.MPIdent.TL_const
#print axioms Open.YangMillsC.MPIdent.base
#print axioms Open.YangMillsC.MPIdent.ident
#print axioms Open.YangMillsC.MPIdent.momP_TL
#print axioms Open.YangMillsC.MPIdent.vl_app
#print axioms Open.YangMillsC.MPIdent.vl_scale
#print axioms Open.YangMillsC.MPIdent.vl_mul
#print axioms Open.YangMillsC.MPIdent.vl_C
#print axioms Open.YangMillsC.MPIdent.vl_V
#print axioms Open.YangMillsC.MPIdent.vl_cond
#print axioms Open.YangMillsC.MPIdent.vl_quat
#print axioms Open.YangMillsC.MPIdent.vl_substMono
#print axioms Open.YangMillsC.MPIdent.vl_subst
#print axioms Open.YangMillsC.MPIdent.momP_peq
#print axioms Open.YangMillsC.MPIdent.haar_congr
