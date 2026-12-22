/-
  T330 piece 2540. found/Pnp2540 -- W37 attack (pp), step 5a: the Tardos-Barrington conclusion for depth-2 MOD_6
  with top accepting set {0}.
  Walls avoided: W53 (top set {0}, Pnp2524.zero_hard) for bottom gates of bounded fan-in; Tardos-Barrington 1998
  (Lemma 3 and Corollary 2, original checked). A depth-2 formula reads N(x) = k0 + #{bottom gates true} and accepts
  when N = 0 mod 6 (top6). Suppose the mod-3 count has an F_3 character-sum representation P of degree at most D
  (hrep), and on every choice of k block vectors each bottom gate, read as a function of eps, misses some eps_i (hind).
  If (D + D) 2^k < s, k s <= n and k >= 1, the formula does not compute AND_n (tb_main). Proof: Pnp2538 gives k
  nonempty blocks on which P is constant, so N mod 3 is the value at 1^n, which is 0. On block inputs AND_n is
  AND_k of eps (and_inp) and the formula is the negated parity of N, contradicting Pnp2530.no_par_and.
    * and_iff, and_false_ex, inp_true, blk, and_inp, top6, fz_inj, comp, sum_comp, tb_main.
  CIC dependence: none.
-/
import found.Pnp2538
import found.Pnp2530
import found.Pnp2537
import lib.Semi
namespace Found.Pnp2540
set_option autoImplicit false
open Found.Pnp2466
open Found.Pnp2466.Z3
open Found.Pnp2468 (andB shx)
open Found.Pnp2469 (sumF)
open Found.Pnp2492 (S3)
open Found.Pnp2496 (par m3)
open Found.Pnp2497 (fz cz cz_m3)
open Found.Pnp2519 (ltB)
open Found.Pnp2530 (sumH AllInd no_par_and)
open Found.Pnp2532 (DegL sumF_ext)
open Found.Pnp2534 (xinC sub_rng)
open Found.Pnp2535 (ltB_ge)
open Found.Pnp2536 (cv inp Inv cv_ext)
open Found.Pnp2537 (ltB_lt)
open Found.Pnp2538 (NE blocks)

theorem and_iff : forall (n : Nat) (x : Nat -> Bool), andB n x = true <-> forall v, v < n -> x v = true
  | 0, _ => ⟨fun _ _ hv => absurd hv (Nat.not_succ_le_zero _), fun _ => rfl⟩
  | n + 1, x => by
    constructor
    · intro h; exact Found.Pnp2532.and_all (n + 1) x h
    · intro h
      show (x 0 && andB n (shx x)) = true
      rw [h 0 (Nat.zero_lt_succ n), (and_iff n (shx x)).2 (fun v hv => h (v + 1) (Nat.succ_lt_succ hv))]; rfl

theorem and_false_ex : forall (s : Nat) (y : Nat -> Bool), andB s y = false -> Exists fun r => r < s /\ y r = false
  | 0, _, h => Bool.noConfusion h
  | s + 1, y, h => by
    cases e : y 0 with
    | false => exact ⟨0, Nat.zero_lt_succ s, e⟩
    | true =>
      have h' : (y 0 && andB s (shx y)) = false := h
      rw [e] at h'
      have ⟨r, hr, hy⟩ := and_false_ex s (shx y) h'
      exact ⟨r + 1, Nat.succ_lt_succ hr, hy⟩

theorem inp_true (s v : Nat) : forall (ys : List (Nat -> Bool)) (o : Nat),
    xinC s o (cv s o ys (fun _ => true)) (fun _ => true) v = true
  | [], o => Found.Pnp2536.xin_true s o v
  | y :: ys, o => by
    show cond (ltB v (o + s)) (y (v - o) || true) (xinC s (o + s) (cv s (o + s) ys (shx (fun _ => true))) (fun _ => true) v) = true
    cases ltB v (o + s) with
    | true => cases y (v - o) <;> rfl
    | false => exact inp_true s v ys (o + s)

theorem blk (s : Nat) : forall (ys : List (Nat -> Bool)) (o : Nat) (eps : Nat -> Bool) (j : Nat), j < ys.length -> NE s ys ->
    Exists fun r => r < s /\ xinC s o (cv s o ys eps) (fun _ => true) (o + j * s + r) = eps j
  | [], _, _, _, hj, _ => absurd hj (Nat.not_succ_le_zero _)
  | y :: ys, o, eps, 0, _, hn => by
    have ⟨r, hr, hy⟩ := and_false_ex s y hn.1
    refine ⟨r, hr, ?_⟩
    have ev : o + 0 * s + r = o + r := by rw [Nat.zero_mul, Nat.add_zero]
    rw [ev]
    show cond (ltB (o + r) (o + s)) (y ((o + r) - o) || eps 0) (xinC s (o + s) (cv s (o + s) ys (shx eps)) (fun _ => true) (o + r)) = eps 0
    have hl : o + r < o + s := Nat.add_lt_add_left hr o
    rw [ltB_lt _ _ hl, (sub_rng o r s hl).1, hy]; rfl
  | y :: ys, o, eps, j + 1, hj, hn => by
    have ⟨r, hr, hv⟩ := blk s ys (o + s) (shx eps) j (Nat.lt_of_succ_lt_succ hj) hn.2
    refine ⟨r, hr, ?_⟩
    have ev : o + (j + 1) * s + r = o + s + j * s + r := by
      rw [Nat.succ_mul]
      generalize j * s = js
      generalize o = a; generalize r = b; generalize s = c
      lib_nat
    rw [ev]
    show cond (ltB (o + s + j * s + r) (o + s)) _ (xinC s (o + s) (cv s (o + s) ys (shx eps)) (fun _ => true) (o + s + j * s + r)) = eps (j + 1)
    rw [ltB_ge _ _ (Nat.le_trans (Nat.le_add_right (o + s) (j * s)) (Nat.le_add_right _ r))]
    exact hv

/-- **On block inputs AND_n is AND_k of the block vector.** -/
theorem and_inp (n s : Nat) (ys : List (Nat -> Bool)) (hn : NE s ys) (hk : ys.length * s <= n) (eps : Nat -> Bool) :
    andB n (inp s ys eps) = andB ys.length eps := by
  cases e : andB ys.length eps with
  | true =>
    have ha := (and_iff ys.length eps).1 e
    refine (and_iff n _).2 (fun v _ => ?_)
    show xinC s 0 (cv s 0 ys eps) (fun _ => true) v = true
    rw [← cv_ext s (fun _ => true) v ys 0 (fun _ => true) eps (fun i hi => (ha i hi).symm)]
    exact inp_true s v ys 0
  | false =>
    have ⟨j, hj, hf⟩ := and_false_ex ys.length eps e
    have ⟨r, hr, hv⟩ := blk s ys 0 eps j hj hn
    cases h : andB n (inp s ys eps) with
    | false => rfl
    | true =>
      have hlt : 0 + j * s + r < n := by
        rw [Nat.zero_add]
        have t1 : j * s + r < j * s + s := Nat.add_lt_add_left hr _
        have t2 : j * s + s <= ys.length * s := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right s hj
        exact Nat.lt_of_lt_of_le t1 (Nat.le_trans t2 hk)
      have q := (and_iff n _).1 h _ hlt
      have q' : inp s ys eps (0 + j * s + r) = eps j := hv
      rw [q', hf] at q
      exact Bool.noConfusion q

def z0 : S3 -> Bool
  | .s0 => true
  | .s1 => false
  | .s2 => false

/-- The top gate with accepting set {0}: N = 0 mod 6. -/
def top6 (N : Nat) : Bool := !(par N) && z0 (m3 N)

theorem fz_inj : forall a b : S3, fz a = fz b -> a = b
  | .s0, .s0, _ => rfl
  | .s1, .s1, _ => rfl
  | .s2, .s2, _ => rfl
  | .s0, .s1, h => Z3.noConfusion h
  | .s0, .s2, h => Z3.noConfusion h
  | .s1, .s0, h => Z3.noConfusion h
  | .s1, .s2, h => Z3.noConfusion h
  | .s2, .s0, h => Z3.noConfusion h
  | .s2, .s1, h => Z3.noConfusion h

/-- The gates as functions of the block vector. -/
def comp (s : Nat) (ys : List (Nat -> Bool)) : List ((Nat -> Bool) -> Bool) -> List ((Nat -> Bool) -> Bool)
  | [] => []
  | h :: G => (fun eps => h (inp s ys eps)) :: comp s ys G

theorem sum_comp (s : Nat) (ys : List (Nat -> Bool)) (eps : Nat -> Bool) : forall G : List ((Nat -> Bool) -> Bool),
    sumH eps (comp s ys G) = sumH (inp s ys eps) G
  | [] => rfl
  | h :: G => by
    show cond (h (inp s ys eps)) (sumH eps (comp s ys G) + 1) (sumH eps (comp s ys G)) =
      cond (h (inp s ys eps)) (sumH (inp s ys eps) G + 1) (sumH (inp s ys eps) G)
    rw [sum_comp s ys eps G]

/-- **Tardos-Barrington for depth-2 MOD_6 with top set {0}: no such formula computes AND_n.** -/
theorem tb_main (n s D k : Nat) (P : List (Prod Z3 (Nat -> Bool))) (hP : DegL n D P) (hs : (D + D) * 2 ^ k < s)
    (hk : 1 <= k) (hn : k * s <= n) (k0 : Nat) (G : List ((Nat -> Bool) -> Bool))
    (hrep : forall x, sumF n P x = cz (k0 + sumH x G))
    (hind : forall ys : List (Nat -> Bool), ys.length = k -> AllInd k (comp s ys G))
    (hf : forall x, top6 (k0 + sumH x G) = andB n x) : False := by
  have ⟨ys, hl, hne, hI⟩ := blocks n s D k P hP hs
  have h1 : top6 (k0 + sumH (fun _ => true) G) = true := by
    rw [hf]; exact (and_iff n _).2 (fun _ _ => rfl)
  have h1b := Found.Pnp2532.band_t _ _ h1
  have m1 : m3 (k0 + sumH (fun _ => true) G) = .s0 := by
    have q := h1b.2
    cases e : m3 (k0 + sumH (fun _ => true) G) with
    | s0 => rfl
    | s1 => rw [e] at q; exact Bool.noConfusion q
    | s2 => rw [e] at q; exact Bool.noConfusion q
  have hm : forall eps, m3 (k0 + sumH (inp s ys eps) G) = .s0 := by
    intro eps
    have t := hI eps
    rw [hrep, hrep, cz_m3, cz_m3, m1] at t
    exact fz_inj _ _ t
  apply no_par_and k hk k0 (comp s ys G) (hind ys hl) true
  intro eps
  rw [sum_comp]
  have t := hf (inp s ys eps)
  rw [and_inp n s ys hne (by rw [hl]; exact hn) eps, hl] at t
  have t2 : top6 (k0 + sumH (inp s ys eps) G) = !(par (k0 + sumH (inp s ys eps) G)) := by
    show (!(par (k0 + sumH (inp s ys eps) G)) && z0 (m3 (k0 + sumH (inp s ys eps) G))) = _
    rw [hm eps]; cases par (k0 + sumH (inp s ys eps) G) <;> rfl
  rw [t2] at t
  rw [← t]
  cases par (k0 + sumH (inp s ys eps) G) <;> rfl

end Found.Pnp2540

#print axioms Found.Pnp2540.and_iff
#print axioms Found.Pnp2540.and_false_ex
#print axioms Found.Pnp2540.inp_true
#print axioms Found.Pnp2540.blk
#print axioms Found.Pnp2540.and_inp
#print axioms Found.Pnp2540.fz_inj
#print axioms Found.Pnp2540.sum_comp
#print axioms Found.Pnp2540.tb_main
