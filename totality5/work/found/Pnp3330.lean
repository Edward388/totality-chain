/-
  T330 piece 3330. found/Pnp3330 -- H67 route (i), MagU piece U3c-6c-4: the goodness test is true on every input laid
  out with the live chain's seeds.
  For fixed parameters the live chain (Pnp2829.approx_oneUL, s = L, start point the head of allBits (n + 1)) chooses one
  seed family g. Take any input z whose layout functions give the seed-cutter parameters of g (Az z = kk (R K1),
  Adz z = kk K1, wz z = R K1, wdz z = K1, az z = kk with K1 = l L + 2, Kz z = R), seed bits sf z = encSd g (R + 1), and
  nz z = n, Lz z = L, lz z = l, hz z = hh, mz z = n + 1, round count j + 1, and a table Tz z of length pow2 (n + 1)
  with no small consistent circuit. Then the goodness test gZB of the guarded seed search is true at z (gZB_good):
  seed_fit (Pnp3320) gives the cutter facts, gZB_iff (Pnp3321) turns the test into the round count Ec <= 1, and the
  live chain gives Ec <= 1.
    * gZB_good.
  CIC dependence: none.
-/
import found.Pnp3325
namespace Found.Pnp3330
set_option autoImplicit false
open Found.Pnp9 (pow2)
open Found.Pnp8 (allBits)
open Found.Pnp614 (cList)
open Found.Pnp679 (rdW)
open Found.Pnp2512 (NG runN WFC)
open Found.Pnp2665 (RW)
open Found.Pnp2655 (pairsW)
open Found.Pnp2806 (qbL)

/-- **the goodness test is true on every input laid out with the live chain's seeds.** -/
theorem gZB_good (n k h E L : Nat) (hkh : k + 1 = (h + 1) + (h + 1)) (hN : (allBits (n + 1)).length * 2 ^ k < (E + 1) ^ (h + 1))
    (l c R kk hh j : Nat) (hc : 1 ≤ c) (hkk : kk + 1 = hh + hh)
    (hNN : (qbL (pairsW (allBits (n + 1)) (j + 1))).length * 2 ^ kk < pow2 c ^ hh)
    (hM : ((RW n L L).length ^ l + 1) * pow2 c ≤ pow2 (R + 1))
    (hb : 2 * (pow2 c * pow2 c * 2) * E ^ l ≤ (E + 1) ^ l)
    (hRl : (RW n L L).length ^ l ≤ 2 ^ (j + 1)) (hl : 2 * (pow2 c * pow2 c * 2) + 1 ≤ 2 ^ l) :
    Exists fun g : Nat -> List (List Bool) =>
      (forall m, m < R + 1 -> (g m).length = kk /\ forall w, List.Mem w (g m) -> w.length = m * (l * L + 1) + m) /\
      forall (jl : List Bool -> Nat) (Az Adz wz wdz az Kz : List Bool -> Nat) (sf Tz : List Bool -> List Bool)
        (nz Lz lz hz : List Bool -> Nat) (rz : List Bool -> List Bool) (mz : List Bool -> Nat) (z : List Bool),
      Az z = kk * (R * (l * L + 2)) -> Adz z = kk * (l * L + 2) -> wz z = R * (l * L + 2) -> wdz z = l * L + 2 ->
      az z = kk -> Kz z = R -> sf z = Found.Pnp3312.encSd g (R + 1) ->
      nz z = n -> Lz z = L -> lz z = l -> hz z = hh -> mz z = n + 1 ->
      jl (Found.Pnp3265.zI (Kz z + 1) (Tz z) (nz z) (Lz z) (lz z) (hz z) (Found.Pnp3314.seedsB (Az z) (Adz z) (wz z) (wdz z) (az z) (Kz z + 1) (sf z) []) (rz z) (allBits (mz z))) = j + 1 ->
      pow2 (mz z) = (Tz z).length ->
      (forall (C : List NG) (o : Nat), WFC (n + 1) 0 C -> o < n + 1 + C.length -> C.length ≤ 3 + k * L + 3 * (h + 1) * k ->
        Exists fun y => List.Mem y (allBits (n + 1)) /\ rdW (runN y C) o ≠ Found.Pnp3127.nthD (Tz z) (Found.Owf295.val y)) ->
      Found.Pnp3318.gZB jl Az Adz wz wdz az Kz sf Tz nz Lz lz hz rz mz z = true := by
  obtain ⟨d, pts', e⟩ := Found.Owf8.allBits_cons (n + 1)
  have hpts : forall y, List.Mem y (allBits (n + 1)) -> y.length = n + 1 :=
    fun y hy => Found.Pnp8.allBits_len (n + 1) y (Found.Pnp2673.mem_InL y (allBits (n + 1)) hy)
  obtain ⟨g, hg, hall⟩ := Found.Pnp2829.approx_oneUL n L k h E L (allBits (n + 1)) hpts hkh hN l c (R + 1) kk hh (j + 1)
    hc hkk hNN hM hb d hRl hl
  refine ⟨g, hg, fun jl Az Adz wz wdz az Kz sf Tz nz Lz lz hz rz mz z hA hAd hw hwd ha hK hs hn hL hl' hh hm hjz hT hno => ?_⟩
  have sf0 := Found.Pnp3320.seed_fit l L kk R g (fun m hm => (hg m hm).2) (fun m hm => (hg m hm).1)
  have es : (Found.Pnp3314.seedsB (Az z) (Adz z) (wz z) (wdz z) (az z) (Kz z + 1) (sf z) []) =
      Found.Pnp3314.seedsB (kk * (R * (l * L + 2))) (kk * (l * L + 2)) (R * (l * L + 2)) (l * L + 2) kk (R + 1)
        (Found.Pnp3312.encSd g (R + 1)) [] := by
    rw [hA, hAd, hw, hwd, ha, hK, hs]
  have hMg : Kz z + 1 <= (Found.Pnp3314.seedsB (Az z) (Adz z) (wz z) (wdz z) (az z) (Kz z + 1) (sf z) []).length := by
    rw [es, hK]
    exact sf0.2.2
  have hsel : forall i, i < Kz z + 1 -> Found.Pnp3160.selS (Found.Pnp3314.seedsB (Az z) (Adz z) (wz z) (wdz z) (az z) (Kz z + 1) (sf z) []) i = cList (fun x => x) (g i) := by
    intro i hi
    rw [es]
    rw [hK] at hi
    exact sf0.1 i hi
  have hgl : forall i, i < Kz z + 1 -> forall w, List.Mem w (g i) -> i * (lz z * Lz z + 1) <= w.length := by
    intro i hi w hw'
    rw [hK] at hi
    rw [hl', hL, (hg i hi).2 w hw']
    exact Nat.le_add_right _ _
  have hj : 0 < jl (Found.Pnp3265.zI (Kz z + 1) (Tz z) (nz z) (Lz z) (lz z) (hz z) (Found.Pnp3314.seedsB (Az z) (Adz z) (wz z) (wdz z) (az z) (Kz z + 1) (sf z) []) (rz z) (allBits (mz z))) := by
    rw [hjz]
    exact Nat.succ_pos j
  obtain ⟨d', pts'', e', hiff⟩ := Found.Pnp3321.gZB_iff g c jl Az Adz wz wdz az Kz sf Tz nz Lz lz hz rz mz z hT hMg hsel hgl hj
  rw [hjz, hn, hL, hl', hK, hh, hm] at hiff
  rw [hm] at e'
  have hd : d = d' := Found.Pnp3325.head_eq d d' pts' pts'' (e.symm.trans e')
  subst hd
  exact hiff.mpr (hall (fun q => Found.Pnp3127.nthD (Tz z) (Found.Owf295.val q)) hno)

end Found.Pnp3330

#print axioms Found.Pnp3330.gZB_good
