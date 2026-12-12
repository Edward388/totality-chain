/-
  T330 piece 298. found/Pnp298 -- fixed-length window indices (route W, step W4c (2)).

  A window index of the succinct tableau is any word z of length L1 + (L + (k1 + K3)) (L = L1 + 1,
  k = k1 + 1, K3 = 3k bits of neighbourhood pattern), read by position:
    time  t = val (first L1 bits ++ [false])      (so t < 2^L1, the depth),
    cell  j = val (next L bits), the all-ones word read as 0   (so j < W = 2^L - 1, the width),
    bit   b = number of leading ones of the next k1 bits        (so b < k),
    pattern p = the last K3 bits.
  widx z is the Pnp273 index idx L t j W b p of these fields (widx_eq, with the range facts
  win_in); conversely every window (t < 2^L1, j < W, b < k, |p| = K3) is widx of some word of
  that length (win_cover). So the clause generator clF (widx z) runs over exactly the window
  clauses of the tableau of depth 2^L1 and width W.
    * allT, jfix, tw, jw, bw, pw, widx, val_snoc, lead_le, allT_ones, allT_eq, len_snoc, lt_of_ne, win_in,
      widx_eq, bfield, lead_field, bfield_len, tk_self, tk_ex, dp_ex, win_cover.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp297
import found.Owf331

namespace Found.Pnp298

open Found.Pnp4 (enc)
open Found.Pnp9 (pow2)
open Found.Pnp20 (selR)
open Found.Pnp23 (tr)
open Found.Owf20 (zs)
open Found.Owf37 (tk dp)
open Found.Owf295 (val)
open Found.Owf308 (binB binB_len binB_val lead zs_len)
open Found.Pnp273 (idx)
open Found.Pnp297 (val_lt val_inj bin_of ones ones_len ones_val)

def allT : List Bool -> Bool
  | [] => true
  | false :: _ => false
  | true :: l => allT l

section
variable (L1 k1 K3 : Nat)

def jfix (u : List Bool) : List Bool := selR (allT u) (zs (L1 + 1)) u

def tw (z : List Bool) : List Bool := tk L1 z ++ [false]
def jw (z : List Bool) : List Bool := jfix L1 (tk (L1 + 1) (dp L1 z))
def bw (z : List Bool) : Nat := lead (tk k1 (dp (L1 + 1) (dp L1 z)))
def pw (z : List Bool) : List Bool := tk K3 (dp k1 (dp (L1 + 1) (dp L1 z)))

def widx (z : List Bool) : List Bool :=
  enc (tw L1 z) (enc (jw L1 z) (enc (ones (L1 + 1)) (enc (tr (bw L1 k1 z)) (pw L1 k1 K3 z))))

end

theorem val_snoc : forall u : List Bool, val (u ++ [false]) = val u
  | [] => rfl
  | false :: u => by
    show val (u ++ [false]) + val (u ++ [false]) = val u + val u
    rw [val_snoc u]
  | true :: u => by
    show val (u ++ [false]) + val (u ++ [false]) + 1 = val u + val u + 1
    rw [val_snoc u]

theorem lead_le : forall l : List Bool, lead l <= l.length
  | [] => Nat.le_refl 0
  | false :: _ => Nat.zero_le _
  | true :: l => Nat.succ_le_succ (lead_le l)

theorem allT_ones : forall n, allT (ones n) = true
  | 0 => rfl
  | n + 1 => allT_ones n

theorem allT_eq : forall u : List Bool, allT u = true -> u = ones u.length
  | [], _ => rfl
  | false :: _, h => nomatch h
  | true :: u, h => congrArg (List.cons true) (allT_eq u h)

theorem len_snoc (u : List Bool) : (u ++ [false]).length = u.length + 1 :=
  Found.Owf37.len_app u [false]

theorem lt_of_ne : forall (W v : Nat), v + 1 <= W + 1 -> (v = W -> False) -> v < W
  | 0, 0, _, hne => False.elim (hne rfl)
  | 0, _ + 1, hle, _ => absurd (Nat.le_of_succ_le_succ hle) (Nat.not_succ_le_zero _)
  | _ + 1, 0, _, _ => Nat.zero_lt_succ _
  | W + 1, v + 1, hle, hne => Nat.succ_lt_succ (lt_of_ne W v (Nat.le_of_succ_le_succ hle)
      (fun e => hne (congrArg Nat.succ e)))

/-- The fields of a word of the right length are in range, and widx is the index of the fields. -/
theorem win_in (L1 k1 K3 : Nat) (z : List Bool) (hz : z.length = L1 + ((L1 + 1) + (k1 + K3))) :
    val (tw L1 z) < pow2 L1 /\ val (jw L1 z) < val (ones (L1 + 1)) /\ bw L1 k1 z < k1 + 1 /\
      (pw L1 k1 K3 z).length = K3 /\ (tw L1 z).length = L1 + 1 /\ (jw L1 z).length = L1 + 1 := by
  have h1 : (tk L1 z).length = L1 := Found.Owf37.len_tk L1 _ z hz
  have d1 : (dp L1 z).length = (L1 + 1) + (k1 + K3) := Found.Owf37.len_dp L1 _ z hz
  have h2 : (tk (L1 + 1) (dp L1 z)).length = L1 + 1 := Found.Owf37.len_tk _ _ _ d1
  have d2 : (dp (L1 + 1) (dp L1 z)).length = k1 + K3 := Found.Owf37.len_dp _ _ _ d1
  have d3 : (dp k1 (dp (L1 + 1) (dp L1 z))).length = K3 + 0 := Found.Owf37.len_dp _ _ _ d2
  have ltw : (tw L1 z).length = L1 + 1 := (len_snoc _).trans (congrArg (fun n => n + 1) h1)
  have ljw : (jw L1 z).length = L1 + 1 := by
    show (selR (allT (tk (L1 + 1) (dp L1 z))) (zs (L1 + 1)) (tk (L1 + 1) (dp L1 z))).length = L1 + 1
    cases allT (tk (L1 + 1) (dp L1 z)) with
    | true => exact zs_len _
    | false => exact h2
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro (Found.Owf37.len_tk K3 0 _ d3) (And.intro ltw ljw))))
  · show val (tk L1 z ++ [false]) < pow2 L1
    rw [val_snoc]
    have v := val_lt (tk L1 z)
    rw [h1] at v
    exact v
  · have hle : val (jw L1 z) + 1 <= val (ones (L1 + 1)) + 1 := by
      rw [ones_val, ← ljw]
      exact val_lt _
    apply lt_of_ne _ _ hle
    intro e
    have ej : jw L1 z = ones (L1 + 1) := val_inj _ _ (ljw.trans (ones_len _).symm) e
    have ej' : jfix L1 (tk (L1 + 1) (dp L1 z)) = ones (L1 + 1) := ej
    unfold jfix at ej'
    cases ha : allT (tk (L1 + 1) (dp L1 z)) with
    | true =>
      rw [ha] at ej'
      cases L1 with
      | zero => exact nomatch ej'
      | succ m => exact nomatch ej'
    | false =>
      rw [ha] at ej'
      have ej'' : tk (L1 + 1) (dp L1 z) = ones (L1 + 1) := ej'
      have t := allT_ones (L1 + 1)
      rw [← ej'', ha] at t
      exact nomatch t
  · exact Nat.lt_succ_of_le (Nat.le_trans (lead_le _) (Nat.le_of_eq (Found.Owf37.len_tk k1 K3 _ d2)))

theorem widx_eq (L1 k1 K3 : Nat) (z : List Bool) (hz : z.length = L1 + ((L1 + 1) + (k1 + K3))) :
    widx L1 k1 K3 z = idx (L1 + 1) (val (tw L1 z)) (val (jw L1 z)) (val (ones (L1 + 1))) (bw L1 k1 z) (pw L1 k1 K3 z) := by
  have ⟨_, _, _, _, ltw, ljw⟩ := win_in L1 k1 K3 z hz
  have e1 : binB (L1 + 1) (val (tw L1 z)) = tw L1 z := by
    have b := bin_of (tw L1 z)
    rw [ltw] at b
    exact b
  have e2 : binB (L1 + 1) (val (jw L1 z)) = jw L1 z := by
    have b := bin_of (jw L1 z)
    rw [ljw] at b
    exact b
  have e3 : binB (L1 + 1) (val (ones (L1 + 1))) = ones (L1 + 1) := by
    have b := bin_of (ones (L1 + 1))
    rw [ones_len] at b
    exact b
  show _ = enc (binB (L1 + 1) (val (tw L1 z))) (enc (binB (L1 + 1) (val (jw L1 z)))
    (enc (binB (L1 + 1) (val (ones (L1 + 1)))) (enc (tr (bw L1 k1 z)) (pw L1 k1 K3 z))))
  rw [e1, e2, e3]
  rfl

/-- The b-field: b ones, then zeros, k1 bits. -/
def bfield : Nat -> Nat -> List Bool
  | 0, _ => []
  | k1 + 1, 0 => false :: bfield k1 0
  | k1 + 1, b + 1 => true :: bfield k1 b

theorem lead_field : forall k1 b : Nat, b <= k1 -> lead (bfield k1 b) = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, 0, _ => rfl
  | k1 + 1, b + 1, h => congrArg Nat.succ (lead_field k1 b (Nat.le_of_succ_le_succ h))

theorem bfield_len : forall k1 b : Nat, (bfield k1 b).length = k1
  | 0, _ => rfl
  | k1 + 1, 0 => congrArg Nat.succ (bfield_len k1 0)
  | k1 + 1, b + 1 => congrArg Nat.succ (bfield_len k1 b)

theorem tk_self : forall p : List Bool, tk p.length p = p
  | [] => rfl
  | b :: p => congrArg (List.cons b) (tk_self p)

theorem tk_ex (u w : List Bool) (n : Nat) (h : u.length = n) : tk n (u ++ w) = u := by
  rw [<- h]; exact Found.Owf331.tk_app_exact u w

theorem dp_ex (u w : List Bool) (n : Nat) (h : u.length = n) : dp n (u ++ w) = w := by
  rw [<- h]; exact Found.Owf331.dp_app_exact u w

/-- Every window of the tableau of depth 2^L1 and width W = 2^(L1+1) - 1 has an index. -/
theorem win_cover (L1 k1 K3 t j b : Nat) (p : List Bool) (ht : t < pow2 L1) (hj : j < val (ones (L1 + 1)))
    (hb : b <= k1) (hp : p.length = K3) :
    Exists fun z : List Bool => z.length = L1 + ((L1 + 1) + (k1 + K3)) /\
      widx L1 k1 K3 z = idx (L1 + 1) t j (val (ones (L1 + 1))) b p := by
  let z := binB L1 t ++ (binB (L1 + 1) j ++ (bfield k1 b ++ p))
  have l1 := binB_len L1 t
  have l2 := binB_len (L1 + 1) j
  have l3 := bfield_len k1 b
  have hz : z.length = L1 + ((L1 + 1) + (k1 + K3)) := by
    show (binB L1 t ++ (binB (L1 + 1) j ++ (bfield k1 b ++ p))).length = _
    rw [Found.Owf37.len_app, Found.Owf37.len_app, Found.Owf37.len_app, l1, l2, l3, hp]
  have e1 : tk L1 z = binB L1 t := tk_ex _ _ L1 l1
  have e2 : dp L1 z = binB (L1 + 1) j ++ (bfield k1 b ++ p) := dp_ex _ _ L1 l1
  have hW1 : val (ones (L1 + 1)) + 1 = pow2 (L1 + 1) := ones_val (L1 + 1)
  have hj1 : j + 1 <= pow2 (L1 + 1) := Nat.le_trans (Nat.succ_le_of_lt hj) (Nat.le_trans (Nat.le_succ _) (Nat.le_of_eq hW1))
  have hall : allT (binB (L1 + 1) j) = false := by
    cases ha : allT (binB (L1 + 1) j) with
    | false => rfl
    | true =>
      have e := allT_eq _ ha
      rw [l2] at e
      have v := congrArg val e
      rw [binB_val (L1 + 1) j hj1] at v
      exact absurd (v ▸ hj) (Nat.lt_irrefl _)
  have ft : val (tw L1 z) = t := by
    show val (tk L1 z ++ [false]) = t
    rw [val_snoc, e1]
    exact binB_val L1 t ht
  have fj : val (jw L1 z) = j := by
    show val (selR (allT (tk (L1 + 1) (dp L1 z))) (zs (L1 + 1)) (tk (L1 + 1) (dp L1 z))) = j
    rw [e2, tk_ex _ _ (L1 + 1) l2, hall]
    exact binB_val (L1 + 1) j hj1
  have fb : bw L1 k1 z = b := by
    show lead (tk k1 (dp (L1 + 1) (dp L1 z))) = b
    rw [e2, dp_ex _ _ (L1 + 1) l2, tk_ex _ _ k1 l3]
    exact lead_field k1 b hb
  have fp : pw L1 k1 K3 z = p := by
    show tk K3 (dp k1 (dp (L1 + 1) (dp L1 z))) = p
    rw [e2, dp_ex _ _ (L1 + 1) l2, dp_ex _ _ k1 l3, <- hp]
    exact tk_self p
  refine Exists.intro z (And.intro hz ?_)
  rw [widx_eq L1 k1 K3 z hz, ft, fj, fb, fp]

end Found.Pnp298

#print axioms Found.Pnp298.val_snoc
#print axioms Found.Pnp298.lead_le
#print axioms Found.Pnp298.allT_ones
#print axioms Found.Pnp298.allT_eq
#print axioms Found.Pnp298.len_snoc
#print axioms Found.Pnp298.lt_of_ne
#print axioms Found.Pnp298.win_in
#print axioms Found.Pnp298.widx_eq
#print axioms Found.Pnp298.lead_field
#print axioms Found.Pnp298.bfield_len
#print axioms Found.Pnp298.tk_self
#print axioms Found.Pnp298.tk_ex
#print axioms Found.Pnp298.dp_ex
#print axioms Found.Pnp298.win_cover
