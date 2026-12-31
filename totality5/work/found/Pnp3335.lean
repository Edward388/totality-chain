/-
  T330 piece 3335. found/Pnp3335 -- H67 route (i), MagU piece U3c-6d-2: the good seed exists with all parameters
  chosen.
  exists_goodS (Pnp3333) has the numeric side conditions of the live chain. With the values of Pnp2850
  (l = 42, c = 3, E = 7, h = n, k = 2n + 1) and the round count t0 = 42 L + 1 (j = 42 L), R = 42 L + 3,
  hh = (n + 3) t0 + 1, kk = hh + (n + 3) t0, they all hold: |allBits (n+1)| = pow2 (n+1) (len_allB with Pnp2665.cnt_true), Pnp2845 (par_E,
  par_hh, cE, cl), Pnp2847 (q_bound), Pnp2849 (cond_M, cond_t0) and |RW n L L| <= 2^L (Pnp2670.rw_len). So for every
  n, L and every laid-out input x whose seed length is sdLen (42 L + 2) kk (42 L + 4), a good seed of that length
  exists (exists_goodP); the only hypotheses left are the layout equations.
    * len_allB, pJ, pHH, pKK, exists_goodP.
  CIC dependence: none.
-/
import found.Pnp3333
import found.Pnp2850
namespace Found.Pnp3335
set_option autoImplicit false
open Found.Pnp9 (pow2)
open Found.Pnp8 (allBits)
open Found.Pnp4 (enc)
open Found.Pnp679 (rdW)
open Found.Pnp2512 (NG runN WFC)
open Found.Pnp2665 (RW)
open Found.Pnp3333 (sdLen)

theorem len_allB (a : Nat) : (allBits a).length = pow2 a :=
  (Found.Pnp2665.cnt_true (allBits a)).symm.trans (Found.Owf8.len_allBits a)

/-- the round count t0 - 1. -/
def pJ (L : Nat) : Nat := L * 42
/-- the half seed count hh. -/
def pHH (n L : Nat) : Nat := (n + 3) * (pJ L + 1) + 1
/-- the seed count kk. -/
def pKK (n L : Nat) : Nat := pHH n L + (n + 3) * (pJ L + 1)

theorem two_le (a : Nat) : 2 ^ a ≤ 2 ^ (a + 1) :=
  Nat.le_trans (Nat.le_add_right (2 ^ a) (2 ^ a)) (Nat.le_of_eq (Nat.mul_two (2 ^ a)).symm)

/-- **with all parameters chosen, a good seed of the right length exists for every laid-out input.** -/
theorem exists_goodP (n L : Nat)
    (jl : List Bool -> Nat) (Az Adz wz wdz az Kz : List Bool -> Nat) (sf Tz : List Bool -> List Bool)
    (nz Lz lz hz : List Bool -> Nat) (rz : List Bool -> List Bool) (mz : List Bool -> Nat)
    (m : List Bool -> Nat) (x : List Bool) (hmx : m x = sdLen (42 * L + 2) (pKK n L) (pJ L + 3 + 1))
    (hA : forall s, s.length = m x -> Az (enc x s) = pKK n L * ((pJ L + 3) * (42 * L + 2)))
    (hAd : forall s, s.length = m x -> Adz (enc x s) = pKK n L * (42 * L + 2))
    (hw : forall s, s.length = m x -> wz (enc x s) = (pJ L + 3) * (42 * L + 2))
    (hwd : forall s, s.length = m x -> wdz (enc x s) = 42 * L + 2)
    (ha : forall s, s.length = m x -> az (enc x s) = pKK n L)
    (hK : forall s, s.length = m x -> Kz (enc x s) = pJ L + 3)
    (hs : forall s, s.length = m x -> sf (enc x s) = s)
    (hn : forall s, s.length = m x -> nz (enc x s) = n)
    (hL : forall s, s.length = m x -> Lz (enc x s) = L)
    (hl' : forall s, s.length = m x -> lz (enc x s) = 42)
    (hhz : forall s, s.length = m x -> hz (enc x s) = pHH n L)
    (hm : forall s, s.length = m x -> mz (enc x s) = n + 1)
    (hjz : forall s, s.length = m x ->
      jl (Found.Pnp3265.zI (Kz (enc x s) + 1) (Tz (enc x s)) (nz (enc x s)) (Lz (enc x s)) (lz (enc x s)) (hz (enc x s))
        (Found.Pnp3314.seedsB (Az (enc x s)) (Adz (enc x s)) (wz (enc x s)) (wdz (enc x s)) (az (enc x s)) (Kz (enc x s) + 1)
          (sf (enc x s)) []) (rz (enc x s)) (allBits (mz (enc x s)))) = pJ L + 1)
    (hT : forall s, s.length = m x -> pow2 (mz (enc x s)) = (Tz (enc x s)).length)
    (hno : forall s, s.length = m x ->
      forall (C : List NG) (o : Nat), WFC (n + 1) 0 C -> o < n + 1 + C.length -> C.length ≤ 3 + (n + 1 + n) * L + 3 * (n + 1) * (n + 1 + n) ->
        Exists fun y => List.Mem y (allBits (n + 1)) /\ rdW (runN y C) o ≠ Found.Pnp3127.nthD (Tz (enc x s)) (Found.Owf295.val y)) :
    Exists fun s : List Bool => s.length = m x /\ Found.Pnp3309.pZ Tz mz (enc x s) = true /\
      Found.Pnp3318.gZB jl Az Adz wz wdz az Kz sf Tz nz Lz lz hz rz mz (enc x s) = true := by
  have hRle : (RW n L L).length ^ 42 ≤ (2 ^ L) ^ 42 := Found.Pnp2670.pow_mono _ _ (Found.Pnp2670.rw_len n L L) 42
  have hlA : (allBits (n + 1)).length ≤ 2 ^ (n + 1) :=
    Nat.le_of_eq ((len_allB (n + 1)).trans (Found.Pnp2847.pw2 (n + 1)))
  have e42 : 42 * L = L * 42 := Nat.mul_comm 42 L
  refine Found.Pnp3333.exists_goodS n (n + 1 + n) n 7 L rfl (Found.Pnp2845.par_E n (n + 1 + n) _ rfl hlA)
    42 3 (pJ L + 3) (pKK n L) (pHH n L) (pJ L) (Nat.le_of_ble_eq_true rfl) rfl
    (Found.Pnp2845.par_hh ((n + 3) * (pJ L + 1)) (pKK n L) _ rfl (Found.Pnp2847.q_bound n (pJ L + 1) (allBits (n + 1)) hlA))
    (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right hRle 1)) (Found.Pnp2849.cond_M L 42))
    Found.Pnp2845.cE (Nat.le_trans hRle (Nat.le_trans (Found.Pnp2849.cond_t0 L 42) (two_le (L * 42)))) Found.Pnp2845.cl
    jl Az Adz wz wdz az Kz sf Tz nz Lz lz hz rz mz m x ?_ ?_ ?_ ?_ ?_ ha hK hs hn hL hl' hhz hm hjz hT hno
  · rw [hmx, e42]
  · intro s hs'; rw [hA s hs', e42]
  · intro s hs'; rw [hAd s hs', e42]
  · intro s hs'; rw [hw s hs', e42]
  · intro s hs'; rw [hwd s hs', e42]

end Found.Pnp3335

#print axioms Found.Pnp3335.len_allB
#print axioms Found.Pnp3335.two_le
#print axioms Found.Pnp3335.exists_goodP
