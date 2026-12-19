/-
  lib/SU2LevelChain.lean — T46 shared library: multiplicities in products of several characters at level k.
    Ch k l i n     Ch [] i n = [i = n], Ch (j :: l) i n = Σ_(m≤k) fus k i j m Ch l m n
    sN_mul_l, sN_swap    scalars and interchange for finite sums of naturals
    Ch_one         i, j, n ≤ k  ->  Ch [j] i n = fus k i j n
    Ch_append      i ≤ k  ->  Ch (a ++ b) i n = Σ_(m≤k) Ch a i m Ch b m n
    Ch_perm        entries ≤ k, a a permutation of b  ->  Ch a i n = Ch b i n
    Ch_ones        i, n ≤ k  ->  Ch (1, ..., 1) i n = V k i m n   (m ones)
    chi_prod       chi_(k+1)(t, 1) = 0  ->  chi_i chi_(j1) ... chi_(jr) = Σ_(n≤k) Ch (j1, ..., jr) i n chi_n
    chain_check    spot checks
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SU2LevelRow

namespace LibSU2LevelChain
open DetChain LibRing LibSU2Char LibSU2SMatrix
open LibSU2Walks LibSU2WalkImages LibSU2BfConv LibSU2PathCK LibSU2LevelMoments LibSU2LevelStart LibSU2LevelSym LibSU2LevelCG
  LibSU2LevelRing LibSU2LevelCur

/-- Multiplicity of chi_n in chi_i chi_(j1) ... chi_(jr) at level k. -/
def Ch (k : Nat) : List Nat → Nat → Nat → Nat
  | [] => fun i n => dl i n
  | j :: l => fun i n => sN (fun m => fus k i j m * Ch k l m n) (k + 1)

theorem sN_mul_l (a : Nat) (f : Nat → Nat) : ∀ M, sN (fun i => a * f i) M = a * sN f M
  | 0 => rfl
  | M + 1 => by show sN (fun i => a * f i) M + a * f M = a * (sN f M + f M); rw [sN_mul_l a f M, Nat.mul_add]

theorem sN_swap (F : Nat → Nat → Nat) (M : Nat) : ∀ N, sN (fun i => sN (F i) M) N = sN (fun j => sN (fun i => F i j) N) M
  | 0 => (sN_zero _ M (fun _ _ => rfl)).symm
  | N + 1 => by
    show sN (fun i => sN (F i) M) N + sN (F N) M = sN (fun j => sN (fun i => F i j) N + F N j) M
    rw [sN_swap F M N, sN_add (fun j => sN (fun i => F i j) N) (F N)]

/-- **Two nested sums with a product of three factors.** -/
theorem sN_assoc (f : Nat → Nat) (g : Nat → Nat → Nat) (h : Nat → Nat) (M : Nat) :
    sN (fun m => f m * sN (fun l => g m l * h l) M) M = sN (fun l => sN (fun m => f m * g m l) M * h l) M := by
  rw [sN_congr _ (fun m => sN (fun l => f m * (g m l * h l)) M) (fun m => (sN_mul_l (f m) _ M).symm) M,
    sN_swap (fun m l => f m * (g m l * h l)) M M]
  exact sN_congr _ _ (fun l => by
    rw [Nat.mul_comm (sN (fun m => f m * g m l) M), ← sN_mul_l]
    exact sN_congr _ _ (fun m => by generalize f m = a; generalize g m l = b; generalize h l = c; lib_nat) M) M

theorem Ch_one (k i j n : Nat) (hn : n ≤ k) : Ch k [j] i n = fus k i j n := (sum_delta (fus k i j) n k).1 hn

/-- **Splitting the list.** -/
theorem Ch_append (k : Nat) (b : List Nat) (n : Nat) : ∀ a i, i ≤ k →
    Ch k (a ++ b) i n = sN (fun m => Ch k a i m * Ch k b m n) (k + 1)
  | [], i, hi => by
    show Ch k b i n = sN (fun m => dl i m * Ch k b m n) (k + 1)
    rw [sN_congr _ (fun m => Ch k b m n * dl m i) (fun m => by rw [LibSU2PathSym.dl_symm, Nat.mul_comm])]
    exact ((sum_delta (fun m => Ch k b m n) i k).1 hi).symm
  | j :: a, i, _ => by
    show sN (fun m => fus k i j m * Ch k (a ++ b) m n) (k + 1) = sN (fun m => sN (fun l => fus k i j l * Ch k a l m) (k + 1) * Ch k b m n) (k + 1)
    rw [← sN_assoc (fus k i j) (Ch k a) (fun m => Ch k b m n) (k + 1)]
    exact sN_congr_lt _ _ _ (fun m hm => by rw [Ch_append k b n a m (Nat.le_of_lt_succ hm)])

/-- **Neighbouring factors commute.** -/
theorem Ch_swap (k a b : Nat) (l : List Nat) (i n : Nat) (ha : a ≤ k) (hb : b ≤ k) (hi : i ≤ k) :
    Ch k (a :: b :: l) i n = Ch k (b :: a :: l) i n := by
  show sN (fun m => fus k i a m * sN (fun r => fus k m b r * Ch k l r n) (k + 1)) (k + 1)
    = sN (fun m => fus k i b m * sN (fun r => fus k m a r * Ch k l r n) (k + 1)) (k + 1)
  rw [sN_assoc (fus k i a) (fun m r => fus k m b r) (fun r => Ch k l r n), sN_assoc (fus k i b) (fun m r => fus k m a r) (fun r => Ch k l r n)]
  exact sN_congr_lt _ _ _ (fun r hr => congrArg (· * Ch k l r n) (F4_23 k i a b r hi ha hb (Nat.le_of_lt_succ hr)))

/-- Every entry of the list is at most k. -/
def Bd (k : Nat) : List Nat → Prop
  | [] => True
  | j :: l => j ≤ k ∧ Bd k l

theorem Bd_perm (k : Nat) {a b : List Nat} (p : List.Perm a b) : Bd k a → Bd k b := by
  induction p with
  | nil => exact id
  | cons x _ ih => exact fun h => ⟨h.1, ih h.2⟩
  | swap x y l => exact fun h => ⟨h.2.1, h.1, h.2.2⟩
  | trans _ _ ih1 ih2 => exact fun h => ih2 (ih1 h)

/-- **The order of the factors does not matter.** -/
theorem Ch_perm (k n : Nat) {a b : List Nat} (p : List.Perm a b) : Bd k a → ∀ i, i ≤ k → Ch k a i n = Ch k b i n := by
  induction p with
  | nil => exact fun _ _ _ => rfl
  | cons x _ ih =>
    exact fun h i _ => sN_congr_lt _ _ _ (fun m hm => by rw [ih h.2 m (Nat.le_of_lt_succ hm)])
  | swap x y l => exact fun h i hi => Ch_swap k y x l i n h.1 h.2.1 hi
  | trans p _ ih1 ih2 => exact fun h i hi => (ih1 h i hi).trans (ih2 (Bd_perm k p h) i hi)

def ones : Nat → List Nat
  | 0 => []
  | m + 1 => 1 :: ones m

theorem V_one (k i n : Nat) (hi : i ≤ k) (hn : n ≤ k) : V k i 1 n = fus k i 1 n := by
  have w : fus k i 1 n = gs (fus k i 0) n := fus_wave k i hi 0 n (Nat.zero_le k) hn
  rw [w, V_succ k i 0 n hn]
  exact gs_congr_le _ _ n (fun x hx => by
    show dl i x = fus k i 0 x
    match Nat.lt_or_ge x (k + 1) with
    | Or.inl h => rw [fus_unit k i x hi (Nat.le_of_lt_succ h)]
    | Or.inr h =>
      rw [Nat.le_antisymm (Nat.le_trans hx (Nat.succ_le_succ hn)) h, fus_wall_n, dl_lt i (k + 1) (Nat.lt_succ_of_le hi)])

/-- **Products of the fundamental character are walks.** -/
theorem Ch_ones (k n : Nat) (hn : n ≤ k) : ∀ m i, i ≤ k → Ch k (ones m) i n = V k i m n
  | 0, _, _ => rfl
  | m + 1, i, hi => by
    rw [Nat.add_comm m 1, V_ck k i 1 hi m n, Nat.add_comm 1 m]
    exact sN_congr_lt _ _ _ (fun l hl => by
      rw [Ch_ones k n hn m l (Nat.le_of_lt_succ hl), V_one k i l hi (Nat.le_of_lt_succ hl)])

section
variable {R : Type} (K : CRing R) (t : R)

theorem cmul (a : Nat) : ∀ b, castN K (a * b) = K.mul (castN K a) (castN K b)
  | 0 => by show K.zero = K.mul (castN K a) K.zero; generalize castN K a = x; lib_ring
  | b + 1 => by
    show castN K (a * b + a) = K.mul (castN K a) (K.add K.one (castN K b))
    rw [cadd, cmul a b]; generalize castN K a = x; generalize castN K b = y; lib_ring

theorem csum (f : Nat → Nat) : ∀ M, castN K (sN f M) = sS K (fun i => castN K (f i)) M
  | 0 => rfl
  | M + 1 => by
    show castN K (sN f M + f M) = K.add (castN K (f M)) (sS K (fun i => castN K (f i)) M)
    rw [cadd, csum f M]; generalize castN K (f M) = x; generalize sS K (fun i => castN K (f i)) M = y; lib_ring

/-- chi_(j1) ... chi_(jr). -/
def prodC : List Nat → R
  | [] => K.one
  | j :: l => K.mul (chi K t K.one j) (prodC l)

/-- **Products of characters at level k.** -/
theorem chi_prod (k : Nat) (hz : chi K t K.one (k + 1) = K.zero) : ∀ l, Bd k l → ∀ i, i ≤ k →
    K.mul (chi K t K.one i) (prodC K t l) = sS K (fun n => K.mul (castN K (Ch k l i n)) (chi K t K.one n)) (k + 1)
  | [], _, i, hi => by
    show K.mul (chi K t K.one i) K.one = sS K (fun n => K.mul (castN K (dl i n)) (chi K t K.one n)) (k + 1)
    rw [(delta_sum K i (fun n => chi K t K.one n) (k + 1)).1 (Nat.lt_succ_of_le hi)]
    generalize chi K t K.one i = a; lib_ring
  | j :: l, h, i, hi => by
    have e : K.mul (chi K t K.one i) (prodC K t (j :: l)) = K.mul (prodC K t l) (K.mul (chi K t K.one i) (chi K t K.one j)) := by
      show K.mul (chi K t K.one i) (K.mul (chi K t K.one j) (prodC K t l)) = _
      generalize chi K t K.one i = a; generalize chi K t K.one j = b; generalize prodC K t l = c; lib_ring
    rw [e, (chi_fus K t k i hi hz j h.1).1]
    unfold Tf
    rw [← LibSU2WalkSpec.sS_mul_left, sS_congr_lt K _ (fun m => sS K (fun n => K.mul (K.mul (castN K (fus k i j m)) (castN K (Ch k l m n))) (chi K t K.one n)) (k + 1)) (k + 1)
      (fun m hm => by
        have r : K.mul (prodC K t l) (K.mul (castN K (fus k i j m)) (chi K t K.one m))
            = K.mul (castN K (fus k i j m)) (K.mul (chi K t K.one m) (prodC K t l)) := by
          generalize prodC K t l = a; generalize castN K (fus k i j m) = b; generalize chi K t K.one m = c; lib_ring
        rw [r, chi_prod k hz l h.2 m (Nat.le_of_lt_succ hm), ← LibSU2WalkSpec.sS_mul_left]
        exact sS_congr K _ _ (fun n => by
          generalize castN K (fus k i j m) = a; generalize castN K (Ch k l m n) = b; generalize chi K t K.one n = c; lib_ring) _),
      LibSU2WalkSpec.sS_swap K (fun m n => K.mul (K.mul (castN K (fus k i j m)) (castN K (Ch k l m n))) (chi K t K.one n))]
    exact sS_congr K _ _ (fun n => by
      show _ = K.mul (castN K (sN (fun m => fus k i j m * Ch k l m n) (k + 1))) (chi K t K.one n)
      have c : K.mul (castN K (sN (fun m => fus k i j m * Ch k l m n) (k + 1))) (chi K t K.one n)
          = K.mul (chi K t K.one n) (sS K (fun m => castN K (fus k i j m * Ch k l m n)) (k + 1)) := by
        rw [csum]; generalize sS K (fun m => castN K (fus k i j m * Ch k l m n)) (k + 1) = a; generalize chi K t K.one n = b; lib_ring
      rw [c, ← LibSU2WalkSpec.sS_mul_left]
      exact sS_congr K _ _ (fun m => by
        rw [cmul]; generalize castN K (fus k i j m) = a; generalize castN K (Ch k l m n) = b; generalize chi K t K.one n = c; lib_ring) _) _

end

/-- **Spot checks at k = 3.** -/
theorem chain_check : Ch 3 [2, 2, 2] 2 2 = 3 ∧ Ch 3 [1, 2, 3] 1 1 = Ch 3 [3, 1, 2] 1 1 ∧ Ch 3 (ones 4) 1 1 = V 3 1 4 1 := by decide

end LibSU2LevelChain

#print axioms LibSU2LevelChain.sN_mul_l
#print axioms LibSU2LevelChain.sN_swap
#print axioms LibSU2LevelChain.sN_assoc
#print axioms LibSU2LevelChain.Ch_one
#print axioms LibSU2LevelChain.Ch_append
#print axioms LibSU2LevelChain.Ch_swap
#print axioms LibSU2LevelChain.Bd_perm
#print axioms LibSU2LevelChain.Ch_perm
#print axioms LibSU2LevelChain.V_one
#print axioms LibSU2LevelChain.Ch_ones
#print axioms LibSU2LevelChain.cmul
#print axioms LibSU2LevelChain.csum
#print axioms LibSU2LevelChain.chi_prod
#print axioms LibSU2LevelChain.chain_check
