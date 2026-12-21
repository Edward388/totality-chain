/-
  T330 piece 2322. found/Pnp2322 -- the description of the compiled circuit has polynomial length (cell 3, ACC0
  formulas as circuits 6).

  Every gate of compA n f reads wires below the number of wires (comp_ok) and variable numbers at most vs f, and an
  AND / OR gate has at most mz f children, so every gate code has at most B = Z (W + 7) + V + 4 W + 40 bits, where W
  is a bound for the number of wires, V for vs f and Z for mz f (gates_ok). With lenD, sumG_le, wires_le and encA_ge
  this gives desc_len: if every modulus in f is at most M, the description encD of compA 0 f has at most descB E M
  bits, a polynomial in the code length E = |encA f []| and M.
    * fl, len_fl, lenL_le, endP_eq, gate_lf, lf_and, lf_or, allB_gen, allB_mono, lay_ok, toV, toW, toZ, w7, gates_ok,
      gatesL_ok, descB, mono_poly, desc_len.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2320
import found.Pnp2321

namespace Found.Pnp2322

set_option autoImplicit false

open Found.Pnp314 (FmV)
open Found.Pnp679 (Circ)
open Found.Pnp760 (encD)
open Found.Pnp815 (AF AFL)
open Found.Pnp821 (encA mz mzL)
open Found.Pnp827 (modLe modLeL)
open Found.Pnp2317 (genF)
open Found.Pnp2318 (vI gate init0 lay endP modC prv prv_lt ltAll ltAll_mono)
open Found.Pnp2319 (compA compL andF orF comp_ok compL_ok)
open Found.Pnp2320 (lenL len_outs len_modC wires_le)
open Found.Pnp2321 (lf allB allB_app sumG_le lenD le_via vs vsL encA_ge)
open Found.Pnp650 (len_app)

def fl : Nat -> List Bool
  | 0 => []
  | k + 1 => false :: fl k

theorem len_fl : forall k : Nat, (fl k).length = k
  | 0 => rfl
  | k + 1 => congrArg Nat.succ (len_fl k)

theorem lenL_le : forall l : AFL, lenL l <= mzL l
  | .nil => Nat.le_refl 0
  | .cons f l => by
    show lenL l + 1 <= mz f + mzL l + 1
    exact Nat.succ_le_succ (Nat.le_trans (lenL_le l) (Nat.le_add_left _ _))

theorem endP_eq (m : Nat) : forall (p : Nat) (os : List Nat), endP m p os = p + os.length * m
  | p, [] => by
    show p = p + 0 * m
    rw [Nat.zero_mul]
    exact (Nat.add_zero p).symm
  | p, _ :: os => by
    show endP m (p + m) os = p + (os.length + 1) * m
    rw [endP_eq m (p + m) os]
    lib_nat

theorem gate_lf (a b c W : Nat) (ha : a < W) (hb : b < W) (hc : c < W) :
    (a + 4) + ((c + 4) + 3) + 3 + ((b + 4) + (c + 4) + 3) + 3 <= 4 * W + 28 :=
  le_via _ _ ((a + 1) + (b + 1) + (c + 1) + (c + 1) + 24) (W + W + W + W + 24 + 4)
    (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ha hb) hc) hc) 24)
      (Nat.le_add_right _ 4)) (by lib_nat) (by lib_nat)

theorem lf_and (W K : Nat) (hK : K <= W) : forall os : List Nat, ltAll K os -> lf (andF os) <= os.length * (W + 7) + 3
  | [], _ => by
    show 3 <= 0 * (W + 7) + 3
    rw [Nat.zero_mul]
    exact Nat.le_refl 3
  | o :: os, h => by
    show (o + 4) + lf (andF os) + 3 <= (os.length + 1) * (W + 7) + 3
    have ho : o + 1 <= W := Nat.le_trans h.1 hK
    exact le_via _ _ ((o + 1) + lf (andF os) + 6) (W + (os.length * (W + 7) + 3) + 6 + 1)
      (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add ho (lf_and W K hK os h.2)) 6) (Nat.le_succ _)) (by lib_nat) (by lib_nat)

theorem lf_or (W K : Nat) (hK : K <= W) : forall os : List Nat, ltAll K os -> lf (orF os) <= os.length * (W + 7) + 3
  | [], _ => by
    show 3 <= 0 * (W + 7) + 3
    rw [Nat.zero_mul]
    exact Nat.le_refl 3
  | o :: os, h => by
    show (o + 4) + lf (orF os) + 3 <= (os.length + 1) * (W + 7) + 3
    have ho : o + 1 <= W := Nat.le_trans h.1 hK
    exact le_via _ _ ((o + 1) + lf (orF os) + 6) (W + (os.length * (W + 7) + 3) + 6 + 1)
      (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add ho (lf_or W K hK os h.2)) 6) (Nat.le_succ _)) (by lib_nat) (by lib_nat)

theorem allB_gen (B : Nat) (f : Nat -> FmV (Sum Nat Nat)) : forall k : Nat, (forall r, r < k -> lf (f r) <= B) ->
    allB B (genF f k)
  | 0, _ => True.intro
  | k + 1, h => by
    show allB B (genF f k ++ [f k])
    exact allB_app B _ _ (allB_gen B f k (fun r hr => h r (Nat.lt_trans hr (Nat.lt_succ_self k))))
      (And.intro (h k (Nat.lt_succ_self k)) True.intro)

theorem allB_mono (B B' : Nat) (h : B <= B') : forall C : Circ, allB B C -> allB B' C
  | [], _ => True.intro
  | _ :: C, hC => And.intro (Nat.le_trans hC.1 h) (allB_mono B B' h C hC.2)

theorem lay_ok (M' W : Nat) (hM : 0 < M') : forall (os : List Nat) (p : Nat), p + os.length * M' <= W -> ltAll W os ->
    allB (4 * W + 28) (lay M' p os)
  | [], _, _, _ => True.intro
  | o :: os, p, hp0, ho => by
    have hp : p + (os.length + 1) * M' <= W := hp0
    have h1 : p + M' <= W := Nat.le_trans (le_via _ _ (p + M') (p + M' + os.length * M') (Nat.le_add_right _ _) rfl (by lib_nat)) hp
    have h2 : p + M' + os.length * M' <= W := le_via _ _ _ _ hp (by lib_nat) rfl
    show allB _ (genF (gate M' p o) M' ++ lay M' (p + M') os)
    refine allB_app _ _ _ (allB_gen _ _ M' (fun r hr => ?_)) (lay_ok M' W hM os (p + M') h2 ho.2)
    show (p + r + 4) + ((o + 4) + 3) + 3 + ((p + prv M' r + 4) + (o + 4) + 3) + 3 <= 4 * W + 28
    exact gate_lf _ _ _ W (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr p) h1)
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (prv_lt M' r hM hr) p) h1) ho.1

theorem toV (x W V Z : Nat) (h : x <= V + 4) : x <= Z * (W + 7) + V + 4 * W + 40 :=
  le_via _ _ x (V + 4 + (Z * (W + 7) + 4 * W + 36)) (Nat.le_trans h (Nat.le_add_right _ _)) rfl (by lib_nat)

theorem toW (x W V Z : Nat) (h : x <= 4 * W + 28) : x <= Z * (W + 7) + V + 4 * W + 40 :=
  le_via _ _ x (4 * W + 28 + (Z * (W + 7) + V + 12)) (Nat.le_trans h (Nat.le_add_right _ _)) rfl (by lib_nat)

theorem toZ (x W V Z : Nat) (h : x <= Z * (W + 7) + 3) : x <= Z * (W + 7) + V + 4 * W + 40 :=
  le_via _ _ x (Z * (W + 7) + 3 + (V + 4 * W + 37)) (Nat.le_trans h (Nat.le_add_right _ _)) rfl (by lib_nat)

theorem w7 (o W : Nat) (h : o < W) : (o + 4) + 3 <= 4 * W + 28 :=
  le_via _ _ ((o + 1) + 6) (W + (3 * W + 22) + 6) (Nat.add_le_add_right (Nat.le_trans h (Nat.le_add_right W _)) 6)
    (by lib_nat) (by lib_nat)

theorem kZ (k L Z W : Nat) (hk : k <= L) (hL : L + 1 <= Z) : k * (W + 7) + 3 <= Z * (W + 7) + 3 :=
  Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_trans hk (Nat.le_trans (Nat.le_succ L) hL))) 3

mutual
theorem gates_ok (W V Z : Nat) : forall (f : AF) (n : Nat), n + (compA n f).1.length <= W -> vs f <= V -> mz f <= Z ->
    allB (Z * (W + 7) + V + 4 * W + 40) (compA n f).1
  | .var i, _, _, hV, _ => And.intro (toV _ W V Z (Nat.add_le_add_right hV 4)) True.intro
  | .neg f, n, hW, hV, hZ => by
    have hW' : n + ((compA n f).1 ++ [FmV.neg (vI (compA n f).2)]).length <= W := hW
    rw [len_app] at hW'
    have hl : n + (compA n f).1.length + 1 <= W := hW'
    have ho := (comp_ok (fun _ => false) f n (fl n) (len_fl n)).1
    show allB _ ((compA n f).1 ++ [FmV.neg (vI (compA n f).2)])
    exact allB_app _ _ _ (gates_ok W V Z f n (Nat.le_trans (Nat.le_succ _) hl) hV (Nat.le_trans (Nat.le_succ _) hZ))
      (And.intro (toW _ W V Z (w7 _ W (Nat.lt_of_lt_of_le ho (Nat.le_trans (Nat.le_succ _) hl)))) True.intro)
  | .andG l, n, hW, hV, hZ => by
    have hW' : n + ((compL n l).1 ++ [andF (compL n l).2]).length <= W := hW
    rw [len_app] at hW'
    have hl : n + (compL n l).1.length + 1 <= W := hW'
    have hk := (compL_ok (fun _ => false) l n (fl n) (len_fl n)).1
    show allB _ ((compL n l).1 ++ [andF (compL n l).2])
    have hz : mzL l + 1 <= Z := hZ
    refine allB_app _ _ _ (gatesL_ok W V Z l n (Nat.le_trans (Nat.le_succ _) hl) hV (Nat.le_trans (Nat.le_succ _) hz))
      (And.intro (toZ _ W V Z ?_) True.intro)
    have e := lf_and W _ (Nat.le_trans (Nat.le_succ _) hl) _ hk
    rw [len_outs] at e
    exact Nat.le_trans e (kZ _ _ Z W (lenL_le l) hz)
  | .orG l, n, hW, hV, hZ => by
    have hW' : n + ((compL n l).1 ++ [orF (compL n l).2]).length <= W := hW
    rw [len_app] at hW'
    have hl : n + (compL n l).1.length + 1 <= W := hW'
    have hk := (compL_ok (fun _ => false) l n (fl n) (len_fl n)).1
    show allB _ ((compL n l).1 ++ [orF (compL n l).2])
    have hz : mzL l + 1 <= Z := hZ
    refine allB_app _ _ _ (gatesL_ok W V Z l n (Nat.le_trans (Nat.le_succ _) hl) hV (Nat.le_trans (Nat.le_succ _) hz))
      (And.intro (toZ _ W V Z ?_) True.intro)
    have e := lf_or W _ (Nat.le_trans (Nat.le_succ _) hl) _ hk
    rw [len_outs] at e
    exact Nat.le_trans e (kZ _ _ Z W (lenL_le l) hz)
  | .modG 0 l, n, hW, hV, hZ => by
    have hW' : n + ((compL n l).1 ++ [orF (compL n l).2]).length <= W := hW
    rw [len_app] at hW'
    have hl : n + (compL n l).1.length + 1 <= W := hW'
    have hk := (compL_ok (fun _ => false) l n (fl n) (len_fl n)).1
    show allB _ ((compL n l).1 ++ [orF (compL n l).2])
    have hz : mzL l + 1 <= Z := hZ
    refine allB_app _ _ _ (gatesL_ok W V Z l n (Nat.le_trans (Nat.le_succ _) hl) hV (Nat.le_trans (Nat.le_succ _) hz))
      (And.intro (toZ _ W V Z ?_) True.intro)
    have e := lf_or W _ (Nat.le_trans (Nat.le_succ _) hl) _ hk
    rw [len_outs] at e
    exact Nat.le_trans e (kZ _ _ Z W (lenL_le l) hz)
  | .modG (m + 1) l, n, hW, hV, hZ => by
    have hW' : n + ((compL n l).1 ++ modC (m + 1) (n + (compL n l).1.length) (compL n l).2).length <= W := hW
    rw [len_app, len_modC] at hW'
    have hk := (compL_ok (fun _ => false) l n (fl n) (len_fl n)).1
    have hz : mzL l + 1 <= Z := hZ
    have hA : n + (compL n l).1.length <= W :=
      Nat.le_trans (le_via _ _ _ (n + (compL n l).1.length + ((m + 1) + (compL n l).2.length * (m + 1) + 1))
        (Nat.le_add_right _ _) rfl (by lib_nat)) hW'
    have hlay : n + (compL n l).1.length + (compL n l).2.length * (m + 1) <= W :=
      Nat.le_trans (le_via _ _ _ (n + (compL n l).1.length + (compL n l).2.length * (m + 1) + ((m + 1) + 1))
        (Nat.le_add_right _ _) rfl (by lib_nat)) hW'
    have hend : n + (compL n l).1.length + (compL n l).2.length * (m + 1) < W :=
      Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_via _ _ _
        (n + (compL n l).1.length + (compL n l).2.length * (m + 1) + 1 + (m + 1)) (Nat.le_add_right _ _) rfl rfl))
        (le_via _ _ _ _ hW' (by lib_nat) rfl)
    have hos : ltAll W (compL n l).2 := ltAll_mono _ W hA _ hk
    show allB _ ((compL n l).1 ++ (genF init0 (m + 1) ++ lay (m + 1) (n + (compL n l).1.length) (compL n l).2 ++
      [FmV.neg (vI (endP (m + 1) (n + (compL n l).1.length) (compL n l).2))]))
    refine allB_app _ _ _ (gatesL_ok W V Z l n hA hV (Nat.le_trans (Nat.le_succ _) hz))
      (allB_app _ _ _ (allB_app _ _ _ (allB_gen _ _ (m + 1) (fun r _ => toW _ W V Z
        (Nat.le_trans (Nat.le_add_left 3 25) (Nat.le_add_left 28 _))))
        (allB_mono _ _ (toW _ W V Z (Nat.le_refl _)) _ (lay_ok (m + 1) W (Nat.succ_pos m) (compL n l).2 _ hlay hos)))
        (And.intro (toW _ W V Z (w7 _ W ?_)) True.intro))
    rw [endP_eq]
    exact hend

theorem gatesL_ok (W V Z : Nat) : forall (l : AFL) (n : Nat), n + (compL n l).1.length <= W -> vsL l <= V ->
    mzL l <= Z -> allB (Z * (W + 7) + V + 4 * W + 40) (compL n l).1
  | .nil, _, _, _, _ => True.intro
  | .cons f l, n, hW, hV, hZ => by
    have hW' : n + ((compA n f).1 ++ (compL (n + (compA n f).1.length) l).1).length <= W := hW
    rw [len_app] at hW'
    have hV' : vs f + vsL l <= V := hV
    have hZ' : mz f + mzL l + 1 <= Z := hZ
    show allB _ ((compA n f).1 ++ (compL (n + (compA n f).1.length) l).1)
    refine allB_app _ _ _ (gates_ok W V Z f n ?_ (Nat.le_trans (Nat.le_add_right _ _) hV')
      (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)) hZ'))
      (gatesL_ok W V Z l _ (le_via _ _ _ _ hW' (by lib_nat) rfl) (Nat.le_trans (Nat.le_add_left _ _) hV')
        (Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_succ _)) hZ'))
    exact Nat.le_trans (le_via _ _ _ (n + (compA n f).1.length + (compL (n + (compA n f).1.length) l).1.length)
      (Nat.le_add_right _ _) rfl (by lib_nat)) hW'
end

def descB (E M : Nat) : Nat :=
  (E + 1) * (E + 1) * (M + 2) * (E * ((E + 1) * (E + 1) * (M + 2) + 7) + E + 4 * ((E + 1) * (E + 1) * (M + 2)) + 41) +
    (E + 1) * (E + 1) * (M + 2) + 2

theorem mono_poly (W Wb Z E V : Nat) (hW : W <= Wb) (hZ : Z <= E) (hV : V <= E) :
    W * (Z * (W + 7) + V + 4 * W + 41) + W + 2 <= Wb * (E * (Wb + 7) + E + 4 * Wb + 41) + Wb + 2 :=
  Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul hW (Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul hZ (Nat.add_le_add_right hW 7)) hV) (Nat.mul_le_mul_left 4 hW)) 41)) hW) 2

/-- The description of the circuit of an ACC0 formula has length polynomial in the formula code length. -/
theorem desc_len (M : Nat) (f : AF) (h : modLe M f) :
    (encD (compA 0 f).1 (compA 0 f).2).length <= descB (encA f []).length M := by
  have hE : 0 + mz f + vs f <= (encA f []).length := encA_ge f []
  have hZ : mz f <= (encA f []).length := Nat.le_trans (le_via _ _ _ (0 + mz f + vs f) (Nat.le_add_right _ _) (by lib_nat) rfl) hE
  have hV : vs f <= (encA f []).length := Nat.le_trans (le_via _ _ _ (0 + mz f + vs f) (Nat.le_add_left _ _) rfl rfl) hE
  have hWb : (compA 0 f).1.length <= (mz f + 1) * (mz f + 1) * (M + 2) := wires_le M f 0 h
  have hW2 : (compA 0 f).1.length <= ((encA f []).length + 1) * ((encA f []).length + 1) * (M + 2) :=
    Nat.le_trans hWb (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.succ_le_succ hZ) (Nat.succ_le_succ hZ)))
  have h0 : 0 + (compA 0 f).1.length <= (compA 0 f).1.length := by rw [Nat.zero_add]; exact Nat.le_refl _
  have hB := sumG_le _ _ (gates_ok (compA 0 f).1.length (vs f) (mz f) f 0 h0 (Nat.le_refl _) (Nat.le_refl _))
  have ho : (compA 0 f).2 < 0 + (compA 0 f).1.length := (comp_ok (fun _ => false) f 0 [] rfl).1
  rw [Nat.zero_add] at ho
  rw [lenD]
  have hs : Found.Pnp2321.sumG (compA 0 f).1 + (compA 0 f).2 + 2 <=
      (compA 0 f).1.length * (mz f * ((compA 0 f).1.length + 7) + vs f + 4 * (compA 0 f).1.length + 41) +
        (compA 0 f).1.length + 2 :=
    Nat.add_le_add_right (Nat.add_le_add (le_via _ _ _ _ hB rfl (by lib_nat)) (Nat.le_of_lt ho)) 2
  exact Nat.le_trans hs (mono_poly _ _ _ _ _ hW2 hZ hV)

end Found.Pnp2322
#print axioms Found.Pnp2322.fl
#print axioms Found.Pnp2322.len_fl
#print axioms Found.Pnp2322.lenL_le
#print axioms Found.Pnp2322.endP_eq
#print axioms Found.Pnp2322.gate_lf
#print axioms Found.Pnp2322.lf_and
#print axioms Found.Pnp2322.lf_or
#print axioms Found.Pnp2322.allB_gen
#print axioms Found.Pnp2322.allB_mono
#print axioms Found.Pnp2322.lay_ok
#print axioms Found.Pnp2322.toV
#print axioms Found.Pnp2322.toW
#print axioms Found.Pnp2322.toZ
#print axioms Found.Pnp2322.w7
#print axioms Found.Pnp2322.kZ
#print axioms Found.Pnp2322.gates_ok
#print axioms Found.Pnp2322.gatesL_ok
#print axioms Found.Pnp2322.descB
#print axioms Found.Pnp2322.mono_poly
#print axioms Found.Pnp2322.desc_len
