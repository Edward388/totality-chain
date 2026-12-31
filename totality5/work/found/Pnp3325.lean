/-
  T330 piece 3325. found/Pnp3325 -- H67 route (i), MagU piece U3c-6c-3: a good seed for the varying-width cutter.
  The live chain chooses one seed family g for every table (Pnp2829.approx_oneUL, with s = L and start point the head
  d of allBits (n + 1)): kk words in round m, each of length m (l L + 1) + m, and for every table f with no small
  consistent circuit the rounds leave at most one consistent code. Writing g as seed bits encSd g (R + 1), the cutter
  seedsB recovers g (seed_fit, Pnp3320), so for every table T of length pow2 (n + 1) whose values have no small
  consistent circuit, the loop's goodness test on these seeds is true (good_seedB; good_allBits of Pnp3299 and the
  head equality head_eq). This is the "a good seed exists" input of the guarded seed search.
    * head_eq, good_seedB.
  CIC dependence: none.
-/
import found.Pnp3320
import found.Pnp3321
import found.Pnp2829
namespace Found.Pnp3325
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp9 (pow2)
open Found.Pnp8 (allBits)
open Found.Pnp614 (cList)
open Found.Owf215 (iterL)
open Found.Pnp679 (rdW)
open Found.Pnp2512 (NG runN WFC)
open Found.Pnp2665 (RW)
open Found.Pnp2655 (pairsW)
open Found.Pnp2806 (qbL)
open Found.Pnp3160 (gR hR ctxG)
open Found.Pnp3028 (CT)
open Found.Pnp3067 (stepR)
open Found.Pnp3069 (st)
open Found.Pnp3105 (Fr2)
open Found.Pnp3108 (ptL)
open Found.Pnp3111 (qfL)

theorem head_eq {A : Type} (d d' : A) (l l' : List A) (h : d :: l = d' :: l') : d = d' :=
  congrArg (fun x => lcase d (fun y _ => y) x) h

/-- **a good seed for the varying-width cutter.** -/
theorem good_seedB (n k h E L : Nat) (hkh : k + 1 = (h + 1) + (h + 1)) (hN : (allBits (n + 1)).length * 2 ^ k < (E + 1) ^ (h + 1))
    (l c R kk hh j : Nat) (hc : 1 ≤ c) (hkk : kk + 1 = hh + hh)
    (hNN : (qbL (pairsW (allBits (n + 1)) (j + 1))).length * 2 ^ kk < pow2 c ^ hh)
    (hM : ((RW n L L).length ^ l + 1) * pow2 c ≤ pow2 (R + 1))
    (hb : 2 * (pow2 c * pow2 c * 2) * E ^ l ≤ (E + 1) ^ l)
    (hRl : (RW n L L).length ^ l ≤ 2 ^ (j + 1)) (hl : 2 * (pow2 c * pow2 c * 2) + 1 ≤ 2 ^ l) :
    Exists fun g : Nat -> List (List Bool) =>
      (forall m, m < R + 1 -> (g m).length = kk /\ forall z, List.Mem z (g m) -> z.length = m * (l * L + 1) + m) /\
      forall (T rest : List Bool), pow2 (n + 1) = T.length ->
      (forall (C : List NG) (o : Nat), WFC (n + 1) 0 C -> o < n + 1 + C.length -> C.length ≤ 3 + k * L + 3 * (h + 1) * k ->
        Exists fun y => List.Mem y (allBits (n + 1)) /\ rdW (runN y C) o ≠ Found.Pnp3127.nthD T (Found.Owf295.val y)) ->
      Found.Pnp3263.goodT (Found.Pnp3291.gInF (Found.Pnp3294.lastQ (iterL (stepR (Fr2 (qfL (Found.Pnp3156.qL gR hR))
        (ptL (P := .list .bool) (fun y => y)))) (j + 1)
        (st (cList (fun x => x) (Found.Pnp3112.seedL tr (R + 1))) (enc T (enc (tr n) (enc (tr L) (enc (tr l) (ctxG hh (Found.Pnp3314.seedsB (kk * (R * (l * L + 2))) (kk * (l * L + 2)) (R * (l * L + 2)) (l * L + 2) kk (R + 1) (Found.Pnp3312.encSd g (R + 1)) []) rest)))))
          (enc (cList (fun x => x) (allBits (n + 1))) [])
          (cV (vc (CT (.list (.list .bool))) (((0 : Nat), []) : Ty.D (CT (.list (.list .bool)))))))))) = true := by
  obtain ⟨d, pts', e⟩ := Found.Owf8.allBits_cons (n + 1)
  have hpts : forall y, List.Mem y (allBits (n + 1)) -> y.length = n + 1 :=
    fun y hy => Found.Pnp8.allBits_len (n + 1) y (Found.Pnp2673.mem_InL y (allBits (n + 1)) hy)
  obtain ⟨g, hg, hall⟩ := Found.Pnp2829.approx_oneUL n L k h E L (allBits (n + 1)) hpts hkh hN l c (R + 1) kk hh (j + 1)
    hc hkk hNN hM hb d hRl hl
  refine ⟨g, hg, fun T rest hT hno => ?_⟩
  have sf := Found.Pnp3320.seed_fit l L kk R g (fun m hm => (hg m hm).2) (fun m hm => (hg m hm).1)
  obtain ⟨d', pts'', e', _, hiff⟩ := Found.Pnp3299.good_allBits g n L l (R + 1) c hh (Found.Pnp3314.seedsB (kk * (R * (l * L + 2))) (kk * (l * L + 2)) (R * (l * L + 2)) (l * L + 2) kk (R + 1) (Found.Pnp3312.encSd g (R + 1)) []) rest T (n + 1) hT sf.2.2 sf.1 sf.2.1 j
  have hd : d = d' := head_eq d d' pts' pts'' (e.symm.trans e')
  subst hd
  exact hiff.mpr (hall (fun q => Found.Pnp3127.nthD T (Found.Owf295.val q)) hno)

end Found.Pnp3325

#print axioms Found.Pnp3325.head_eq
#print axioms Found.Pnp3325.good_seedB
