/-
  T330 piece 3333. found/Pnp3333 -- H67 route (i), MagU piece U3c-6d-1: a good seed exists for every laid-out input.
  The seed bits encSd g (R + 1) of the live chain have exact length sdLen K1 kk (R + 1) = sum over m <= R of
  kk (m K1) (len_encSdE). So when the seed length m x of the guarded seed search is that number and the layout of
  enc x s gives the parameters of gZB_good for every seed s of that length (with sf (enc x s) = s), the seed
  s = encSd g (R + 1) of the live chain has the right length, passes the power test pZ and makes the goodness test
  gZB true (exists_goodS). This is the existence hypothesis of find_goodSeedB (Pnp3318).
    * sdLen, len_encSdE, exists_goodS.
  CIC dependence: none.
-/
import found.Pnp3330
namespace Found.Pnp3333
set_option autoImplicit false
open Found.Pnp9 (pow2)
open Found.Pnp8 (allBits)
open Found.Pnp4 (enc)
open Found.Pnp679 (rdW)
open Found.Pnp2512 (NG runN WFC)
open Found.Pnp2665 (RW)
open Found.Pnp2655 (pairsW)
open Found.Pnp2806 (qbL)
open Found.Pnp1653 (AllW)
open Found.Pnp3312 (encSd wordsB len_words len_revL allW_rev)
open Found.Pnp464 (len_app)
open Found.Pnp3108 (revL)

/-- the length of the seed bits: block m has a words of length m K1. -/
def sdLen (K1 a : Nat) : Nat -> Nat
  | 0 => 0
  | j + 1 => a * (j * K1) + sdLen K1 a j

theorem len_encSdE (K1 a : Nat) (g : Nat -> List (List Bool)) : forall j : Nat,
    (forall m, m < j -> (g m).length = a /\ AllW (m * K1) (g m)) -> (encSd g j).length = sdLen K1 a j
  | 0, _ => rfl
  | j + 1, hg => by
    have hR := hg j (Nat.lt_succ_self j)
    show (wordsB (revL (g j)) ++ encSd g j).length = a * (j * K1) + sdLen K1 a j
    rw [len_app, len_words (j * K1) (revL (g j)) (allW_rev (j * K1) (g j) hR.2), len_revL, hR.1,
      len_encSdE K1 a g j (fun m hm => hg m (Nat.lt_succ_of_lt hm))]

/-- **a good seed of the right length exists for every laid-out input.** -/
theorem exists_goodS (n k h E L : Nat) (hkh : k + 1 = (h + 1) + (h + 1)) (hN : (allBits (n + 1)).length * 2 ^ k < (E + 1) ^ (h + 1))
    (l c R kk hh j : Nat) (hc : 1 ≤ c) (hkk : kk + 1 = hh + hh)
    (hNN : (qbL (pairsW (allBits (n + 1)) (j + 1))).length * 2 ^ kk < pow2 c ^ hh)
    (hM : ((RW n L L).length ^ l + 1) * pow2 c ≤ pow2 (R + 1))
    (hb : 2 * (pow2 c * pow2 c * 2) * E ^ l ≤ (E + 1) ^ l)
    (hRl : (RW n L L).length ^ l ≤ 2 ^ (j + 1)) (hl : 2 * (pow2 c * pow2 c * 2) + 1 ≤ 2 ^ l)
    (jl : List Bool -> Nat) (Az Adz wz wdz az Kz : List Bool -> Nat) (sf Tz : List Bool -> List Bool)
    (nz Lz lz hz : List Bool -> Nat) (rz : List Bool -> List Bool) (mz : List Bool -> Nat)
    (m : List Bool -> Nat) (x : List Bool) (hmx : m x = sdLen (l * L + 2) kk (R + 1))
    (hA : forall s, s.length = m x -> Az (enc x s) = kk * (R * (l * L + 2)))
    (hAd : forall s, s.length = m x -> Adz (enc x s) = kk * (l * L + 2))
    (hw : forall s, s.length = m x -> wz (enc x s) = R * (l * L + 2))
    (hwd : forall s, s.length = m x -> wdz (enc x s) = l * L + 2)
    (ha : forall s, s.length = m x -> az (enc x s) = kk)
    (hK : forall s, s.length = m x -> Kz (enc x s) = R)
    (hs : forall s, s.length = m x -> sf (enc x s) = s)
    (hn : forall s, s.length = m x -> nz (enc x s) = n)
    (hL : forall s, s.length = m x -> Lz (enc x s) = L)
    (hl' : forall s, s.length = m x -> lz (enc x s) = l)
    (hhz : forall s, s.length = m x -> hz (enc x s) = hh)
    (hm : forall s, s.length = m x -> mz (enc x s) = n + 1)
    (hjz : forall s, s.length = m x ->
      jl (Found.Pnp3265.zI (Kz (enc x s) + 1) (Tz (enc x s)) (nz (enc x s)) (Lz (enc x s)) (lz (enc x s)) (hz (enc x s))
        (Found.Pnp3314.seedsB (Az (enc x s)) (Adz (enc x s)) (wz (enc x s)) (wdz (enc x s)) (az (enc x s)) (Kz (enc x s) + 1)
          (sf (enc x s)) []) (rz (enc x s)) (allBits (mz (enc x s)))) = j + 1)
    (hT : forall s, s.length = m x -> pow2 (mz (enc x s)) = (Tz (enc x s)).length)
    (hno : forall s, s.length = m x ->
      forall (C : List NG) (o : Nat), WFC (n + 1) 0 C -> o < n + 1 + C.length -> C.length ≤ 3 + k * L + 3 * (h + 1) * k ->
        Exists fun y => List.Mem y (allBits (n + 1)) /\ rdW (runN y C) o ≠ Found.Pnp3127.nthD (Tz (enc x s)) (Found.Owf295.val y)) :
    Exists fun s : List Bool => s.length = m x /\ Found.Pnp3309.pZ Tz mz (enc x s) = true /\
      Found.Pnp3318.gZB jl Az Adz wz wdz az Kz sf Tz nz Lz lz hz rz mz (enc x s) = true := by
  obtain ⟨g, hg, hgood⟩ := Found.Pnp3330.gZB_good n k h E L hkh hN l c R kk hh j hc hkk hNN hM hb hRl hl
  have hlen : (encSd g (R + 1)).length = m x :=
    (len_encSdE (l * L + 2) kk g (R + 1) (fun m' hm' => ⟨(hg m' hm').1,
      Found.Pnp3320.allW_K m' (l * L) (g m') (hg m' hm').2⟩)).trans hmx.symm
  refine ⟨encSd g (R + 1), hlen, (Found.Pnp3289.isPow_iff _ _).mpr (hT _ hlen), ?_⟩
  exact hgood jl Az Adz wz wdz az Kz sf Tz nz Lz lz hz rz mz (enc x (encSd g (R + 1)))
    (hA _ hlen) (hAd _ hlen) (hw _ hlen) (hwd _ hlen) (ha _ hlen) (hK _ hlen) (hs _ hlen)
    (hn _ hlen) (hL _ hlen) (hl' _ hlen) (hhz _ hlen) (hm _ hlen) (hjz _ hlen) (hT _ hlen) (hno _ hlen)

end Found.Pnp3333

#print axioms Found.Pnp3333.len_encSdE
#print axioms Found.Pnp3333.exists_goodS
