/-
  lib/SU2LevelSurf.lean — T46 shared library: surfaces with marked points at level k and evaluation at a character.
    ev K t k f       Σ_(a≤k) f(a) chi_a(t)
    ev_mu            chi_(k+1)(t, 1) = 0  ->  ev (Mu k f i) = chi_i ev f
    om, om_sq        om = ev (tr_ k) = Σ_(j≤k) chi_j^2
    ev_hd, ev_hp     Σ_n Hd i n chi_n = om chi_i,  Σ_n Hp g i n chi_n = om^g chi_i
    Ch_mu            Ch k l i n = Mu k (Ch k l 0) i n
    Mu_commute       multiplication matrices commute
    Sf k g l n       Σ_(m≤k) Hp k g 0 m Ch k l m n, genus g with points l and n
    ev_sf            Σ_n Sf k g l n chi_n = om^g chi_(j1) ... chi_(jr)
    Sf_perm          the order of the points does not matter
    Sf_loop          Σ_(a≤k) Sf k g (a :: a :: l) n = Sf k (g + 1) l n   (joining two points adds a handle)
    surf_check       spot checks
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SU2LevelHandle

namespace LibSU2LevelSurf
open DetChain LibRing LibSU2Char LibSU2SMatrix
open LibSU2Walks LibSU2WalkImages LibSU2BfConv LibSU2PathCK LibSU2LevelMoments LibSU2LevelSym LibSU2LevelCG
  LibSU2LevelRing LibSU2LevelCur LibSU2LevelRow LibSU2LevelChain LibSU2LevelHandle

/-- Convolution of two label functions by the fusion rules. -/
def cv (k : Nat) (f g : Nat → Nat) (l : Nat) : Nat := sN (fun a => f a * Mu k g a l) (k + 1)

theorem cv_comm (k : Nat) (f g : Nat → Nat) (l : Nat) : cv k f g l = cv k g f l := by
  have e : ∀ u v : Nat → Nat, cv k u v l = sN (fun a => sN (fun b => u a * (v b * fus k a b l)) (k + 1)) (k + 1) := fun u v =>
    sN_congr _ _ (fun a => (sN_mul_l (u a) _ _).symm) _
  rw [e f g, e g f, sN_swap (fun a b => f a * (g b * fus k a b l)) (k + 1) (k + 1)]
  exact sN_congr _ _ (fun b => sN_congr _ _ (fun a => by
    rw [fus_comm k a b l]; generalize f a = x; generalize g b = y; generalize fus k b a l = z; lib_nat) _) _

/-- **Multiplication matrices commute.** -/
theorem Mu_commute (k : Nat) (f g : Nat → Nat) (i n : Nat) (hi : i ≤ k) (hn : n ≤ k) :
    sN (fun m => Mu k f i m * Mu k g m n) (k + 1) = sN (fun m => Mu k g i m * Mu k f m n) (k + 1) := by
  rw [Mu_comp k f g i n hi hn, Mu_comp k g f i n hi hn]
  exact sN_congr _ _ (fun l => congrArg (· * fus k i l n) (cv_comm k f g l)) _

/-- **Every chain matrix is multiplication by its vacuum row.** -/
theorem Ch_mu (k : Nat) : ∀ l i n, i ≤ k → n ≤ k → Ch k l i n = Mu k (Ch k l 0) i n
  | [], i, n, hi, hn => Hp_mu k 0 i n hi hn
  | j :: l, i, n, hi, hn => by
    have unit : ∀ x m, x ≤ k → m ≤ k → fus k x j m = Mu k (fun a => fus k 0 j a) x m := by
      intro x m hx hm
      match Nat.lt_or_ge k j with
      | Or.inr hj =>
        show _ = sN (fun a => fus k 0 j a * fus k x a m) (k + 1)
        rw [sN_congr_lt _ (fun a => fus k x a m * dl a j) (k + 1) (fun a ha => by
          rw [fus_comm k 0 j a, fus_unit k j a hj (Nat.le_of_lt_succ ha), LibSU2PathSym.dl_symm, Nat.mul_comm])]
        exact ((sum_delta (fun a => fus k x a m) j k).1 hj).symm
      | Or.inl hj =>
        have z : ∀ y r, y ≤ k → r ≤ k → fus k y j r = 0 := fun y r hy hr => by
          match Nat.lt_or_ge (y + r) j with
          | Or.inl h => exact fus_of_zero k y j r (cg_far_j y j r h)
          | Or.inr h => exact fus_out k y j r (by
              rw [show y + j + r = y + r + j by lib_nat]
              exact Nat.lt_of_lt_of_le (Nat.add_lt_add hj hj) (Nat.add_le_add_right h j))
        rw [z x m hx hm]
        exact (sN_zero _ _ (fun a ha => by
          show fus k 0 j a * fus k x a m = 0
          rw [z 0 a (Nat.zero_le k) (Nat.le_of_lt_succ ha), Nat.zero_mul])).symm
    have e : ∀ x, x ≤ k → Ch k (j :: l) x n = Mu k (cv k (fun a => fus k 0 j a) (Ch k l 0)) x n := fun x hx => by
      refine Eq.trans ?_ (Mu_comp k (fun a => fus k 0 j a) (Ch k l 0) x n hx hn)
      exact sN_congr_lt _ _ _ (fun m hm => by
        rw [unit x m hx (Nat.le_of_lt_succ hm), Ch_mu k l m n (Nat.le_of_lt_succ hm) hn])
    rw [e i hi]
    refine sN_congr_lt _ _ _ (fun a ha => congrArg (· * fus k i a n) ?_)
    exact (sN_congr_lt _ _ _ (fun m hm => by rw [Ch_mu k l m a (Nat.le_of_lt_succ hm) (Nat.le_of_lt_succ ha)])).symm

/-- Genus g with marked points l and n. -/
def Sf (k g : Nat) (l : List Nat) (n : Nat) : Nat := sN (fun m => Hp k g 0 m * Ch k l m n) (k + 1)

theorem Sf_perm (k g n : Nat) {a b : List Nat} (p : List.Perm a b) (h : Bd k a) : Sf k g a n = Sf k g b n :=
  sN_congr_lt _ _ _ (fun m hm => by rw [Ch_perm k n p h m (Nat.le_of_lt_succ hm)])

theorem Sf_genus (k g : Nat) : Sf k g [] 0 = Zg k g := (sum_delta (Hp k g 0) 0 k).1 (Nat.zero_le k)

/-- **Handles may be attached before or after the points.** -/
theorem Sf_slide (k g : Nat) (l : List Nat) (n : Nat) (hn : n ≤ k) : Sf k g l n = sN (fun m => Ch k l 0 m * Hp k g m n) (k + 1) := by
  have a : Sf k g l n = sN (fun m => Mu k (Hp k g 0) 0 m * Mu k (Ch k l 0) m n) (k + 1) := sN_congr_lt _ _ _ (fun m hm => by
    rw [Mu_vac k _ m (Nat.le_of_lt_succ hm), ← Ch_mu k l m n (Nat.le_of_lt_succ hm) hn])
  rw [a, Mu_commute k _ _ 0 n (Nat.zero_le k) hn]
  exact sN_congr_lt _ _ _ (fun m hm => by
    rw [Mu_vac k _ m (Nat.le_of_lt_succ hm), ← Hp_mu k g m n (Nat.le_of_lt_succ hm) hn])

/-- **Joining two points of the surface adds a handle.** -/
theorem Sf_loop (k g : Nat) (l : List Nat) (n : Nat) : sN (fun a => Sf k g (a :: a :: l) n) (k + 1) = Sf k (g + 1) l n := by
  have two_ : ∀ a m, Ch k (a :: a :: l) m n = sN (fun r => F4 k m a a r * Ch k l r n) (k + 1) := fun a m =>
    sN_assoc (fus k m a) (fun p r => fus k p a r) (fun r => Ch k l r n) (k + 1)
  have row : ∀ m, sN (fun a => Ch k (a :: a :: l) m n) (k + 1) = sN (fun r => Hd k m r * Ch k l r n) (k + 1) := fun m => by
    rw [sN_congr _ _ (fun a => two_ a m), sN_swap (fun a r => F4 k m a a r * Ch k l r n) (k + 1) (k + 1)]
    exact sN_congr _ _ (fun r => by
      show _ = sN (fun a => F4 k m a a r) (k + 1) * Ch k l r n
      rw [Nat.mul_comm, ← sN_mul_l]; exact sN_congr _ _ (fun a => Nat.mul_comm _ _) _) _
  unfold Sf
  rw [sN_swap (fun a m => Hp k g 0 m * Ch k (a :: a :: l) m n) (k + 1) (k + 1),
    sN_congr _ (fun m => Hp k g 0 m * sN (fun r => Hd k m r * Ch k l r n) (k + 1)) (fun m => by rw [sN_mul_l, row m]),
    sN_assoc (Hp k g 0) (Hd k) (fun r => Ch k l r n) (k + 1)]
  exact sN_congr_lt _ _ _ (fun r hr => by
    rw [Hp_add k 1 r g 0 (Nat.zero_le k)]
    refine congrArg (· * Ch k l r n) (sN_congr _ _ (fun m => ?_) _)
    rw [Hp_one k m r (Nat.le_of_lt_succ hr)])

section
variable {R : Type} (K : CRing R) (t : R)

/-- Value of Σ_(a≤k) f a chi_a. -/
def ev (k : Nat) (f : Nat → Nat) : R := sS K (fun n => K.mul (castN K (f n)) (chi K t K.one n)) (k + 1)

/-- **The value of a combination of rows.** -/
theorem ev_comb (k : Nat) (f : Nat → Nat) (G : Nat → Nat → Nat) (M : Nat) :
    ev K t k (fun n => sN (fun a => f a * G a n) M) = sS K (fun a => K.mul (castN K (f a)) (ev K t k (G a))) M := by
  unfold ev
  rw [sS_congr K (fun a => K.mul (castN K (f a)) (sS K (fun n => K.mul (castN K (G a n)) (chi K t K.one n)) (k + 1)))
      (fun a => sS K (fun n => K.mul (castN K (f a)) (K.mul (castN K (G a n)) (chi K t K.one n))) (k + 1))
      (fun a => (LibSU2WalkSpec.sS_mul_left K _ _ _).symm) M,
    LibSU2WalkSpec.sS_swap K (fun a n => K.mul (castN K (f a)) (K.mul (castN K (G a n)) (chi K t K.one n))) (k + 1) M]
  refine sS_congr K _ _ (fun n => ?_) _
  have c : ∀ x y : R, K.mul x y = K.mul y x := fun x y => by lib_ring
  rw [csum, c, ← LibSU2WalkSpec.sS_mul_left]
  exact sS_congr K _ _ (fun a => by
    rw [cmul]; generalize castN K (f a) = x; generalize castN K (G a n) = y; generalize chi K t K.one n = z; lib_ring) _

/-- **The characters are eigenvectors of every multiplication matrix.** -/
theorem ev_mu (k : Nat) (hz : chi K t K.one (k + 1) = K.zero) (f : Nat → Nat) (i : Nat) (hi : i ≤ k) :
    ev K t k (Mu k f i) = K.mul (chi K t K.one i) (ev K t k f) := by
  refine (ev_comb K t k f (fun a n => fus k i a n) (k + 1)).trans ?_
  unfold ev
  rw [← LibSU2WalkSpec.sS_mul_left]
  refine sS_congr_lt K _ _ _ (fun a ha => ?_)
  show K.mul (castN K (f a)) (Tf K t k i a) = _
  rw [← (chi_fus K t k i hi hz a (Nat.le_of_lt_succ ha)).1]
  generalize castN K (f a) = x; generalize chi K t K.one i = y; generalize chi K t K.one a = z; lib_ring

/-- Eigenvalue of the handle matrix. -/
def om (k : Nat) : R := ev K t k (tr_ k)

/-- **om is the sum of the squares of the characters.** -/
theorem om_sq (k : Nat) (hz : chi K t K.one (k + 1) = K.zero) :
    om K t k = sS K (fun j => K.mul (chi K t K.one j) (chi K t K.one j)) (k + 1) := by
  have a : om K t k = ev K t k (fun n => sN (fun j => 1 * fus k j j n) (k + 1)) :=
    sS_congr K _ _ (fun n => by
      rw [show tr_ k n = sN (fun j => 1 * fus k j j n) (k + 1) from sN_congr _ _ (fun j => by rw [Nat.one_mul, fus_swap]) _]) _
  rw [a, ev_comb K t k (fun _ => 1) (fun j n => fus k j j n)]
  refine sS_congr_lt K _ _ _ (fun j hj => ?_)
  rw [(chi_fus K t k j (Nat.le_of_lt_succ hj) hz j (Nat.le_of_lt_succ hj)).1]
  show K.mul (K.add K.one K.zero) (Tf K t k j j) = Tf K t k j j
  generalize Tf K t k j j = x; lib_ring

theorem ev_congr (k : Nat) (f g : Nat → Nat) (h : ∀ n, n ≤ k → f n = g n) : ev K t k f = ev K t k g :=
  sS_congr_lt K _ _ _ (fun n hn => by rw [h n (Nat.le_of_lt_succ hn)])

/-- **The handle matrix acts on the characters by om.** -/
theorem ev_hd (k : Nat) (hz : chi K t K.one (k + 1) = K.zero) (i : Nat) (hi : i ≤ k) :
    ev K t k (Hd k i) = K.mul (om K t k) (chi K t K.one i) := by
  rw [ev_congr K t k (Hd k i) (Mu k (tr_ k) i) (fun n hn => Hd_mu k i n hi hn), ev_mu K t k hz (tr_ k) i hi]
  show K.mul _ (om K t k) = _
  generalize om K t k = x; generalize chi K t K.one i = y; lib_ring

theorem ev_hp (k : Nat) (hz : chi K t K.one (k + 1) = K.zero) : ∀ g i, i ≤ k →
    ev K t k (Hp k g i) = K.mul (pw K (om K t k) g) (chi K t K.one i)
  | 0, i, hi => by
    refine ((delta_sum K i (fun n => chi K t K.one n) (k + 1)).1 (Nat.lt_succ_of_le hi)).trans ?_
    show _ = K.mul K.one _
    generalize chi K t K.one i = y; lib_ring
  | g + 1, i, hi => by
    refine (ev_comb K t k (Hd k i) (Hp k g) (k + 1)).trans ?_
    rw [sS_congr_lt K _ (fun m => K.mul (pw K (om K t k) g) (K.mul (castN K (Hd k i m)) (chi K t K.one m))) (k + 1) (fun m hm => by
      rw [ev_hp k hz g m (Nat.le_of_lt_succ hm)]
      generalize castN K (Hd k i m) = x; generalize pw K (om K t k) g = y; generalize chi K t K.one m = z; lib_ring),
      LibSU2WalkSpec.sS_mul_left]
    have e : sS K (fun m => K.mul (castN K (Hd k i m)) (chi K t K.one m)) (k + 1) = _ := ev_hd K t k hz i hi
    rw [e]
    show _ = K.mul (K.mul (pw K (om K t k) g) (om K t k)) (chi K t K.one i)
    generalize pw K (om K t k) g = z; generalize om K t k = x; generalize chi K t K.one i = y; lib_ring

/-- **Genus g with marked points: the value is om^g times the product of the characters.** -/
theorem ev_sf (k : Nat) (hz : chi K t K.one (k + 1) = K.zero) (g : Nat) (l : List Nat) (hl : Bd k l) :
    ev K t k (Sf k g l) = K.mul (pw K (om K t k) g) (prodC K t l) := by
  refine (ev_comb K t k (Hp k g 0) (Ch k l) (k + 1)).trans ?_
  rw [sS_congr_lt K _ (fun m => K.mul (prodC K t l) (K.mul (castN K (Hp k g 0 m)) (chi K t K.one m))) (k + 1) (fun m hm => by
    have c : ev K t k (Ch k l m) = _ := (chi_prod K t k hz l hl m (Nat.le_of_lt_succ hm)).symm
    rw [c]
    generalize castN K (Hp k g 0 m) = x; generalize prodC K t l = y; generalize chi K t K.one m = z; lib_ring),
    LibSU2WalkSpec.sS_mul_left]
  have e : sS K (fun m => K.mul (castN K (Hp k g 0 m)) (chi K t K.one m)) (k + 1) = _ := ev_hp K t k hz g 0 (Nat.zero_le k)
  rw [e, chi_zero]; generalize pw K (om K t k) g = x; generalize prodC K t l = y; lib_ring

end

/-- **Spot checks: joining two points of the surface adds a handle.** -/
theorem surf_check : sN (fun a => Sf 2 0 [a, a] 2) 3 = Sf 2 1 [] 2 ∧ sN (fun a => Sf 2 1 [a, a] 0) 3 = Zg 2 2 ∧ Sf 2 1 [1, 1] 0 = 4 := by decide

end LibSU2LevelSurf

#print axioms LibSU2LevelSurf.cv_comm
#print axioms LibSU2LevelSurf.Mu_commute
#print axioms LibSU2LevelSurf.Ch_mu
#print axioms LibSU2LevelSurf.Sf_perm
#print axioms LibSU2LevelSurf.Sf_genus
#print axioms LibSU2LevelSurf.Sf_slide
#print axioms LibSU2LevelSurf.Sf_loop
#print axioms LibSU2LevelSurf.ev_comb
#print axioms LibSU2LevelSurf.ev_mu
#print axioms LibSU2LevelSurf.om_sq
#print axioms LibSU2LevelSurf.ev_congr
#print axioms LibSU2LevelSurf.ev_hd
#print axioms LibSU2LevelSurf.ev_hp
#print axioms LibSU2LevelSurf.ev_sf
#print axioms LibSU2LevelSurf.surf_check
