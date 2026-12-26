/-
  T330 piece 2855. found/Pnp2855 -- H67 path (i), piece K6f-24d: the decider at every table length.
  SizeInP needs a circuit at every input length N. With m = lg N (no computation of lg is needed): if m = 0 the
  yes-set yesG k is empty for k >= 1 (a circuit with 0^k = 0 gates has no output wire), and if N is not 2^m both sets
  are empty; in these cases the empty circuit works. If m = n + 1 and N = 2^(n+1), decide_tab (Pnp2853) with
  s n = (n+1)^k decides yesG k against NEx K, the tables with no exact circuit of (lg N + 1)^K gates, as soon as
  Sp n ((n+1)^k) <= (n+2)^K. The size is bF (bsel) (dec_lg). Also: noG K bn bd (Pnp2514) with bn <= bd has no exact
  circuit of lg^K gates (noG_exact), since a table agrees with itself everywhere (agree_self).
    * beq_self, NEx, bsel, bF, yes_zero, dec_lg, beqB_self, agree_self, noG_exact.
  CIC dependence: none.
-/
import found.Pnp2853
import found.Pnp2514
namespace Found.Pnp2855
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

theorem beq_self : forall n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beq_self n

/-- Tables with no exact NAND circuit of (lg N + 1)^K gates. -/
def NEx (K : Nat) (T : List Bool) : Prop :=
  T.length = 2 ^ lg T.length /\ forall (C : List NG) (o : Nat),
    C.length ≤ (lg T.length + 1) ^ K -> WFC (lg T.length) 0 C -> o < lg T.length + C.length -> Not (tabN (lg T.length) C o = T)

def bsel (k : Nat) (e eP eB : Found.Pnp3.PE) : Nat -> Nat -> Nat
  | 0, _ => 0
  | n + 1, N => Found.Pnp2853.szF n ((n + 1) ^ k) e eP eB (Nat.pred N) 0

/-- The size bound of the decider at length N. -/
def bF (k : Nat) (e eP eB : Found.Pnp3.PE) (N : Nat) : Nat := bsel k e eP eB (lg N) N

theorem yes_zero (k : Nat) (T : List Bool) (h0 : lg T.length = 0) (h : Found.Pnp2514.yesG (k + 1) T) : False := by
  obtain ⟨_, C, o, hc, _, ho, _⟩ := h
  rw [h0] at hc ho
  have hc0 : C.length ≤ 0 := hc
  have e0 : C.length = 0 := Nat.le_antisymm hc0 (Nat.zero_le _)
  rw [e0] at ho
  exact Nat.not_lt_zero o ho

/-- **The decider at every length.** -/
theorem dec_lg (hs : InPpoly Found.Pnp2525.sg) :
    Exists fun e : Found.Pnp3.PE => Exists fun eP : Found.Pnp3.PE => Exists fun eB : Found.Pnp3.PE =>
    forall (k K : Nat), (forall n, Found.Pnp2853.Sp n ((n + 1) ^ (k + 1)) ≤ (n + 2) ^ K) ->
      Found.Pnp2514.SizeInP (Found.Pnp2514.yesG (k + 1)) (NEx K) (bF (k + 1) e eP eB) := by
  obtain ⟨e, eP, eB, H⟩ := Found.Pnp2853.decide_tab hs
  refine ⟨e, eP, eB, fun k K hK N => ?_⟩
  have triv : (forall x : List Bool, x.length = N -> Not (Found.Pnp2514.yesG (k + 1) x)) ->
      (forall x : List Bool, x.length = N -> Not (NEx K x)) ->
      Exists fun C : Circ => Exists fun o : Nat => Found.Pnp679.sizeC C ≤ bF (k + 1) e eP eB N /\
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
      · show Found.Pnp679.sizeC C ≤ bsel (k + 1) e eP eB (lg N) N
        rw [hm, hN, <- hly]
        exact hsz
      · have hl : lg x.length = n + 1 := by rw [hx]; exact hm
        obtain ⟨hT, C', o', hc, hwf, ho, htab⟩ := hy
        rw [hl] at hT hc hwf ho htab
        exact (hD x).1 ⟨hT, C', o', hc, hwf, ho, htab⟩
      · have hl : lg x.length = n + 1 := by rw [hx]; exact hm
        obtain ⟨hT, hn'⟩ := hn
        rw [hl] at hT hn'
        exact (hD x).2 ⟨hT, fun C' o' hc hwf ho => hn' C' o' (Nat.le_trans hc (hK n)) hwf ho⟩

theorem beqB_self (a : Bool) : Found.Pnp2512.beqB a a = true := by cases a <;> rfl

theorem agree_self : forall T : List Bool, Found.Pnp2514.agreeN T T = T.length
  | [] => rfl
  | a :: T => by
    show cond (Found.Pnp2512.beqB a a) 1 0 + Found.Pnp2514.agreeN T T = T.length + 1
    rw [beqB_self, agree_self T]
    exact Nat.add_comm 1 _

/-- **A gap no-table has no exact circuit.** -/
theorem noG_exact (K bn bd : Nat) (hb : bn ≤ bd) (T : List Bool) (h : Found.Pnp2514.noG K bn bd T) :
    forall (C : List NG) (o : Nat), C.length ≤ lg T.length ^ K -> WFC (lg T.length) 0 C -> o < lg T.length + C.length ->
      Not (tabN (lg T.length) C o = T) := fun C o hc hwf ho ht => by
  have q := h.2 C o hc hwf ho
  rw [ht, agree_self] at q
  have z : bn * T.length ≤ T.length * bd := by
    rw [Nat.mul_comm T.length bd]
    exact Nat.mul_le_mul hb (Nat.le_refl _)
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le q z)

end Found.Pnp2855

#print axioms Found.Pnp2855.beq_self
#print axioms Found.Pnp2855.yes_zero
#print axioms Found.Pnp2855.dec_lg
#print axioms Found.Pnp2855.beqB_self
#print axioms Found.Pnp2855.agree_self
#print axioms Found.Pnp2855.noG_exact
