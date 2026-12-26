/-
  T330 piece 2863. found/Pnp2863 -- H67 path (i), piece K6f-24e-4: hardness magnification for the gap MCSP.
  With the polynomial bounds of Pnp2861 (Gf <= (n+2)^c, Sp <= (n+2)^K) and the linear size in the table length
  (Pnp2859.szF_lin), the deciders of dec_lg (Pnp2855) have near-linear size: if sg has polynomial circuits, then for
  every k there is c with circuits of size N (lg N + 1)^c separating yesG (k+1) from NEx K at every length N
  (dec_near). By contraposition and the P/poly collapse of Pnp2522 (collapse_P: sg outside P/poly gives S7):
  for every k there is K such that a near-linear circuit lower bound for the gap problem (yesG (k+1), NEx K)
  implies S7 = NP_RM not inside P/poly (mag_e). This is a theorem with no further hypothesis: the magnification
  step of H67 route (i) is closed; what remains for S7 on this route is the lower bound NoNearLinP itself.
    * dec_near, mag_e.
  CIC dependence: none.
-/
import found.Pnp2855
import found.Pnp2861
namespace Found.Pnp2863
set_option autoImplicit false
open Found.Pnp8 (InL allBits)
open Found.Pnp9 (pow2)
open Found.Pnp679 (rdW)
open Found.Owf1 (count beqL)
open Found.Owf8 (sumL)
open Found.Pnp2591 (wcnt)
open Found.Pnp2512 (NG runN WFC)
open Found.Pnp2600 (votes)
open Found.Pnp2603 (GoodR)
open Found.Pnp2607 (filt rightAll)
open Found.Pnp2641 (Ec good_round)
open Found.Pnp2644 (hitZ thr_word)
open Found.Pnp2646 (cntB)
open Found.Pnp2654 (dumL counter_bounds)
open Found.Pnp2655 (DomW pairsW)
open Found.Pnp2658 (seeds_fn round_stepB)
open Found.Pnp2660 (small_of)
open Found.Pnp2662 (len_iterP len_fill rightAll_of mem_filt)
open Found.Pnp2640 (fill)
open Found.Pnp2663 (SxG)
open Found.Pnp2665 (CdW RW)
open Found.Pnp2806 (QP qbL)
open Found.Pnp2807 (CdB)
open Found.Pnp2641 (Ec)
open Found.Pnp2644 (hitZ)
open Found.Pnp2655 (pairsW)
open Found.Pnp2753 (selG)
open Found.Pnp2806 (qbL)
open Found.Pnp679 (Circ InPpoly)
open Found.Pnp2512 (tabN)
open Found.Pnp2507 (lg)
open Found.Pnp2855 (NEx beq_self yes_zero)

/-- **Near-linear deciders for the gap problem from polynomial circuits for sg.** -/
theorem dec_near (hs : InPpoly Found.Pnp2525.sg) (k K : Nat) (hK : forall n, Found.Pnp2853.Sp n ((n + 1) ^ (k + 1)) ≤ (n + 2) ^ K) :
    Exists fun c : Nat => Found.Pnp2514.SizeInP (Found.Pnp2514.yesG (k + 1)) (NEx K) (fun N => N * (lg N + 1) ^ c) := by
  obtain ⟨e, eP, eB, H⟩ := Found.Pnp2853.decide_tab hs
  obtain ⟨cg, hg⟩ := Found.Pnp2861.pb_Gf k e eP eB
  refine ⟨cg, fun N => ?_⟩
  have triv : (forall x : List Bool, x.length = N -> Not (Found.Pnp2514.yesG (k + 1) x)) ->
      (forall x : List Bool, x.length = N -> Not (NEx K x)) ->
      Exists fun C : Circ => Exists fun o : Nat => Found.Pnp679.sizeC C ≤ N * (lg N + 1) ^ cg /\
        forall x : List Bool, x.length = N ->
          (Found.Pnp2514.yesG (k + 1) x -> rdW (Found.Pnp679.evalC (Found.Pnp191.asg x) C) o = true) /\
          (NEx K x -> rdW (Found.Pnp679.evalC (Found.Pnp191.asg x) C) o = false) :=
    fun hy hn => ⟨[], 0, Nat.zero_le _, fun x hx => ⟨fun h => absurd h (hy x hx), fun h => absurd h (hn x hx)⟩⟩
  generalize hm : lg N = m
  cases m with
  | zero =>
    refine ⟨[], 0, Nat.zero_le _, fun x hx => ⟨fun h => ?_, fun _ => rfl⟩⟩
    exact (yes_zero k x (by rw [hx]; exact hm) h).elim
  | succ n =>
    cases hb : Nat.beq N (2 ^ (n + 1)) with
    | false =>
      have bad : forall x : List Bool, x.length = N -> x.length = 2 ^ lg x.length -> False := fun x hx h => by
        rw [hx, hm] at h
        rw [h, beq_self] at hb
        exact nomatch hb
      exact triv (fun x hx h => bad x hx h.1) (fun x hx h => bad x hx h.1)
    | true =>
      have hN : N = 2 ^ (n + 1) := Nat.eq_of_beq_eq_true hb
      obtain ⟨C, w, ly, hly, hsz, hD⟩ := H (fun n => (n + 1) ^ (k + 1)) n
      refine ⟨C, w, ?_, fun x hx => ⟨fun hy => ?_, fun hn => ?_⟩⟩
      · have h1 := Nat.le_trans hsz (Found.Pnp2859.szF_lin n ((n + 1) ^ (k + 1)) e eP eB ly hly)
        rw [hly, <- hN] at h1
        refine Nat.le_trans h1 (Nat.mul_le_mul (Nat.le_refl N) ?_)
        rw [hm]
        exact hg n
      · have hl : lg x.length = n + 1 := by rw [hx]; exact hm
        obtain ⟨hT, C', o', hc, hwf, ho, htab⟩ := hy
        rw [hl] at hT hc hwf ho htab
        exact (hD x).1 ⟨hT, C', o', hc, hwf, ho, htab⟩
      · have hl : lg x.length = n + 1 := by rw [hx]; exact hm
        obtain ⟨hT, hn'⟩ := hn
        rw [hl] at hT hn'
        exact (hD x).2 ⟨hT, fun C' o' hc hwf ho => hn' C' o' (Nat.le_trans hc (hK n)) hwf ho⟩

/-- **Hardness magnification (H67 route i): a near-linear lower bound for the gap problem gives S7.** -/
theorem mag_e (k : Nat) : Exists fun K : Nat =>
    Found.Pnp2514.NoNearLinP (Found.Pnp2514.yesG (k + 1)) (NEx K) -> Found.Pnp2329.S7 := by
  obtain ⟨K, hK⟩ := Found.Pnp2861.pb_Sp k
  exact ⟨K, fun hn => Found.Pnp2522.collapse_P Found.Pnp2525.sg Found.Pnp2456.bridge (fun hs => by
    obtain ⟨c, hc⟩ := dec_near hs k K hK
    exact hn c hc)⟩

end Found.Pnp2863

#print axioms Found.Pnp2863.dec_near
#print axioms Found.Pnp2863.mag_e
