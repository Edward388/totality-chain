/-
  T330 piece 2846. found/Pnp2846 -- W53s attack (b1b), step b1b-4b: MOD_3 of two-form gates computing AND needs
  exponentially many gates; hence the mod 3 colour on even-zero inputs (W53even3) forces exponentially many gates.
  Over F_3 the parity bit zp x m is t + t pm_m chi_all(x) and its negation is t + pm_m chi_all(x) (zp_bit, zn_bit;
  pm_m = (-1)^m, chi_all = (-1)^|x|), two-term polynomials zpP, zpnP. A two-form gate v(L, b) splits as
  bit b * v(L, true) + bit (!b) * v(L, false) (bit_split), so it is the polynomial
  zpP * gateP(v(., true)) + zpnP * gateP(v(., false)) with 4 times the terms of one gate (tg_id, len_tgP). As in
  Pnp2589, a top T of period 3 over t two-form gates computing AND_m gives 2^m <= 1 + K + K^2 with
  K = 1 + t (2G + 2G), G = 4(1 + 2m + 4m^2) (w53g2_and). With even3_g2 (Pnp2844) this bounds the gates of a period-6
  list whose mod 3 colour cuts every input with a zero and an even number of zeros (even3_exp): the parity colouring
  that blocked W53colR is now covered on its hard side (the odd side needs one gate).
    * pm, allT, zp_bit, zn_bit, zpP, zpnP, ev_zpP, ev_zpnP, bit_split, gT, gF, tgP, tg_id, len_tgP, tgsP, ev_tgs,
      len_tgsP, topP2, and_poly2, w53g2_and, lsum_cg, zp_cg, cnt2_one, per_map, even3_exp.
  CIC dependence: none.
-/
import found.Pnp2845
import found.Pnp2589
namespace Found.Pnp2846
set_option autoImplicit false
open LibMod (md)
open Found.Pnp2587 (F3 add mul bit chi evalL no_sparse sgn)
open Found.Pnp2587.F3
open Found.Pnp2579 (Gate gval)
open Found.Pnp2578 (lsum)
open Found.Pnp2588 (Poly zm chi_zm ofN ofN_add gateP gate3_id len_gateP gPoly ev_gPoly len_gPoly interp3 len_app ev_app
  mulP ev_mulP len_mulP)
open Found.Pnp2844 (zp TG tval cnt2 toTG)

def pm : Nat -> F3
  | 0 => o
  | m + 1 => mul (pm m) t

def allT : Nat -> Bool := fun _ => true

theorem zp_bit (x : Nat -> Bool) : forall m, bit (zp x m) = add t (mul t (mul (pm m) (chi allT x m)))
  | 0 => rfl
  | m + 1 => by
    show bit (cond (x m) (zp x m) (!zp x m)) = add t (mul t (mul (mul (pm m) t) (mul (chi allT x m) (sgn (true && x m)))))
    have ih := zp_bit x m
    rw [Found.Pnp2587.m4]
    generalize mul (pm m) (chi allT x m) = P at ih ⊢
    generalize zp x m = b at ih ⊢
    generalize x m = c
    cases c <;> cases b <;> cases P <;> first | rfl | exact nomatch ih

theorem zn_bit (x : Nat -> Bool) (m : Nat) : bit (!zp x m) = add t (mul (pm m) (chi allT x m)) := by
  have ih := zp_bit x m
  generalize mul (pm m) (chi allT x m) = P at ih ⊢
  generalize zp x m = b at ih ⊢
  cases b <;> cases P <;> first | rfl | exact nomatch ih

def zpP (m : Nat) : Poly := [(t, zm), (mul t (pm m), allT)]
def zpnP (m : Nat) : Poly := [(t, zm), (pm m, allT)]

theorem ev_zpP (m : Nat) (x : Nat -> Bool) : evalL m (zpP m) x = bit (zp x m) := by
  show add (mul t (chi zm x m)) (add (mul (mul t (pm m)) (chi allT x m)) z) = _
  rw [chi_zm, Found.Pnp2587.mul_one, Found.Pnp2587.add_zero, Found.Pnp2587.mul_assoc, zp_bit]

theorem ev_zpnP (m : Nat) (x : Nat -> Bool) : evalL m (zpnP m) x = bit (!zp x m) := by
  show add (mul t (chi zm x m)) (add (mul (pm m) (chi allT x m)) z) = _
  rw [chi_zm, Found.Pnp2587.mul_one, Found.Pnp2587.add_zero, zn_bit]

theorem bit_split (f : Bool -> Bool) (b : Bool) :
    bit (f b) = add (mul (bit b) (bit (f true))) (mul (bit (!b)) (bit (f false))) := by
  cases b
  · generalize f true = A
    generalize f false = B
    cases A <;> cases B <;> rfl
  · generalize f true = A
    generalize f false = B
    cases A <;> cases B <;> rfl

def gT (h : TG) : Gate := (h.1, fun L => h.2 L true)
def gF (h : TG) : Gate := (h.1, fun L => h.2 L false)

def tgP (m : Nat) (h : TG) : Poly := mulP (zpP m) (gateP m (gT h)) ++ mulP (zpnP m) (gateP m (gF h))

/-- **A two-form gate is a short F_3 character sum.** -/
theorem tg_id (m : Nat) (h : TG) (hp : forall L b, h.2 (L + 6) b = h.2 L b) (x : Nat -> Bool) :
    bit (tval m h x) = evalL m (tgP m h) x := by
  unfold tgP
  rw [ev_app, ev_mulP, ev_mulP, ev_zpP, ev_zpnP, <- gate3_id m (gT h) (fun v => hp v true) x,
    <- gate3_id m (gF h) (fun v => hp v false) x]
  exact bit_split (h.2 (lsum h.1 x m)) (zp x m)

theorem len_tgP (m : Nat) (h : TG) : (tgP m h).length = (4 * (1 + (2 * m + 2 * m * (2 * m)))) * 2 + (4 * (1 + (2 * m + 2 * m * (2 * m)))) * 2 := by
  unfold tgP
  rw [len_app, len_mulP, len_mulP, len_gateP, len_gateP]
  show 2 * _ + 2 * _ = _
  rw [Nat.mul_comm 2, Nat.mul_comm 2]

def tgsP (m : Nat) : List TG -> Poly
  | [] => []
  | h :: hs => tgP m h ++ tgsP m hs

theorem ev_tgs (m : Nat) (x : Nat -> Bool) : forall hs : List TG, (forall h, List.Mem h hs -> forall L b, h.2 (L + 6) b = h.2 L b) ->
    evalL m (tgsP m hs) x = ofN (cnt2 m x hs)
  | [], _ => rfl
  | h :: hs, hp => by
    show evalL m (tgP m h ++ tgsP m hs) x = ofN (cond (tval m h x) 1 0 + cnt2 m x hs)
    rw [ev_app, ofN_add, Found.Pnp2589.ofN_c1, tg_id m h (hp h (List.Mem.head _)) x,
      ev_tgs m x hs (fun g' h' => hp g' (List.Mem.tail _ h'))]

theorem e_len (a G : Nat) : (a + 1) * G = G + a * G := by lib_nat

theorem len_tgsP (m : Nat) : forall hs : List TG, (tgsP m hs).length = hs.length * ((4 * (1 + (2 * m + 2 * m * (2 * m)))) * 2 + (4 * (1 + (2 * m + 2 * m * (2 * m)))) * 2)
  | [] => (Nat.zero_mul _).symm
  | h :: hs => by
    show (tgP m h ++ tgsP m hs).length = (hs.length + 1) * _
    rw [len_app, len_tgP, len_tgsP m hs]; lib_nat

def topP2 (m c : Nat) (T : Nat -> Bool) (hs : List TG) : Poly := gPoly (T 0) (T 1) (T 2) ((ofN c, zm) :: tgsP m hs)

theorem and_poly2 (m c : Nat) (T : Nat -> Bool) (hT : forall v, T (v + 3) = T v) (hs : List TG)
    (hp : forall h, List.Mem h hs -> forall L b, h.2 (L + 6) b = h.2 L b)
    (hC : forall x, T (c + cnt2 m x hs) = LibAccDagAnd.andB x m) (x : Nat -> Bool) :
    bit (LibAccDagAnd.andB x m) = evalL m (topP2 m c T hs) x := by
  rw [<- hC x, interp3 T hT, ofN_add]
  unfold topP2
  rw [ev_gPoly]
  show _ = Found.Pnp2588.ip3 (T 0) (T 1) (T 2) (add (mul (ofN c) (chi zm x m)) (evalL m (tgsP m hs) x))
  rw [chi_zm, Found.Pnp2587.mul_one, ev_tgs m x hs hp]

/-- **MOD_3 of two-form gates computing AND_m needs 2^m <= 1 + K + K^2.** -/
theorem w53g2_and (m c : Nat) (T : Nat -> Bool) (hT : forall v, T (v + 3) = T v) (hs : List TG)
    (hp : forall h, List.Mem h hs -> forall L b, h.2 (L + 6) b = h.2 L b)
    (hC : forall x, T (c + cnt2 m x hs) = LibAccDagAnd.andB x m) :
    2 ^ m ≤ 1 + ((1 + hs.length * ((4 * (1 + (2 * m + 2 * m * (2 * m)))) * 2 + (4 * (1 + (2 * m + 2 * m * (2 * m)))) * 2)) + (1 + hs.length * ((4 * (1 + (2 * m + 2 * m * (2 * m)))) * 2 + (4 * (1 + (2 * m + 2 * m * (2 * m)))) * 2)) * (1 + hs.length * ((4 * (1 + (2 * m + 2 * m * (2 * m)))) * 2 + (4 * (1 + (2 * m + 2 * m * (2 * m)))) * 2))) := by
  have hl : (topP2 m c T hs).length = 1 + ((1 + hs.length * ((4 * (1 + (2 * m + 2 * m * (2 * m)))) * 2 + (4 * (1 + (2 * m + 2 * m * (2 * m)))) * 2)) + (1 + hs.length * ((4 * (1 + (2 * m + 2 * m * (2 * m)))) * 2 + (4 * (1 + (2 * m + 2 * m * (2 * m)))) * 2)) * (1 + hs.length * ((4 * (1 + (2 * m + 2 * m * (2 * m)))) * 2 + (4 * (1 + (2 * m + 2 * m * (2 * m)))) * 2))) := by
    unfold topP2
    rw [len_gPoly]
    show 1 + ((tgsP m hs).length + 1 + ((tgsP m hs).length + 1) * ((tgsP m hs).length + 1)) = _
    rw [len_tgsP, Nat.add_comm _ 1]
  rw [<- hl]
  cases Found.Pnp2581.lt_or_ge' (topP2 m c T hs).length (2 ^ m) with
  | inr g => exact g
  | inl l =>
    obtain ⟨U, hU⟩ := Found.Pnp2589.exists_out m (topP2 m c T hs) l
    exact False.elim (no_sparse m (topP2 m c T hs) (and_poly2 m c T hT hs hp hC) U hU)

theorem lsum_cg (a : Nat -> Nat) (x y : Nat -> Bool) : forall n, (forall k, k < n -> x k = y k) -> lsum a x n = lsum a y n
  | 0, _ => rfl
  | n + 1, h => by
    show lsum a x n + cond (x n) (a n) 0 = lsum a y n + cond (y n) (a n) 0
    rw [lsum_cg a x y n (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

theorem zp_cg (x y : Nat -> Bool) : forall n, (forall k, k < n -> x k = y k) -> zp x n = zp y n
  | 0, _ => rfl
  | n + 1, h => by
    show cond (x n) (zp x n) (!zp x n) = cond (y n) (zp y n) (!zp y n)
    rw [zp_cg x y n (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

theorem cnt2_one (m : Nat) (x : Nat -> Bool) (hx : LibAccDagAnd.andB x m = true) :
    forall hs : List TG, cnt2 m x hs = cnt2 m (fun _ => true) hs
  | [] => rfl
  | h :: hs => by
    have e : forall k, k < m -> x k = true := fun k hk => Found.Pnp2832.andB_true x m k hk hx
    show cond (h.2 (lsum h.1 x m) (zp x m)) 1 0 + cnt2 m x hs = cond (h.2 (lsum h.1 (fun _ => true) m) (zp (fun _ => true) m)) 1 0 + cnt2 m (fun _ => true) hs
    rw [lsum_cg h.1 x (fun _ => true) m e, zp_cg x (fun _ => true) m e, cnt2_one m x hx hs]

theorem per_map (m : Nat) : forall gs : List Gate, Found.Pnp2678.Per gs ->
    forall h, List.Mem h (gs.map (toTG m)) -> forall L b, h.2 (L + 6) b = h.2 L b
  | [], _, _, hm, _, _ => nomatch hm
  | g :: gs, hp, h, hm, L, b => by
    cases hm with
    | head =>
      show g.2 (L + 6 + cond b (g.1 m) 0) = g.2 (L + cond b (g.1 m) 0)
      rw [Nat.add_right_comm]
      exact hp g (.head _) _
    | tail _ h' => exact per_map m gs (fun g' hg' => hp g' (.tail _ hg')) h h' L b

/-- **W53even3: the mod 3 colour on every input with a zero and an even number of zeros forces exponentially many
  gates.** -/
theorem even3_exp (m : Nat) (gs : List Gate) (hp : Found.Pnp2678.Per gs)
    (h3 : forall y, LibAccDagAnd.andB y (m + 1) = false -> zp y (m + 1) = true -> Found.Pnp2832.cut3 (m + 1) gs y = true) :
    2 ^ m ≤ 1 + ((1 + gs.length * ((4 * (1 + (2 * m + 2 * m * (2 * m)))) * 2 + (4 * (1 + (2 * m + 2 * m * (2 * m)))) * 2)) + (1 + gs.length * ((4 * (1 + (2 * m + 2 * m * (2 * m)))) * 2 + (4 * (1 + (2 * m + 2 * m * (2 * m)))) * 2)) * (1 + gs.length * ((4 * (1 + (2 * m + 2 * m * (2 * m)))) * 2 + (4 * (1 + (2 * m + 2 * m * (2 * m)))) * 2))) := by
  have h := w53g2_and m 0 (Found.Pnp2835.T3 (cnt2 m (fun _ => true) (gs.map (toTG m)))) (Found.Pnp2835.T3_per _)
    (gs.map (toTG m)) (per_map m gs hp) (fun x => by
      rw [Nat.zero_add]
      cases hx : LibAccDagAnd.andB x m with
      | true => rw [cnt2_one m x hx]; exact Found.Pnp2825.beq_self _
      | false => exact Found.Pnp2844.even3_g2 m gs h3 x hx)
  rw [Found.Pnp2694.len_map'] at h
  exact h

end Found.Pnp2846

#print axioms Found.Pnp2846.zp_bit
#print axioms Found.Pnp2846.zn_bit
#print axioms Found.Pnp2846.ev_zpP
#print axioms Found.Pnp2846.ev_zpnP
#print axioms Found.Pnp2846.bit_split
#print axioms Found.Pnp2846.tg_id
#print axioms Found.Pnp2846.len_tgP
#print axioms Found.Pnp2846.ev_tgs
#print axioms Found.Pnp2846.e_len
#print axioms Found.Pnp2846.len_tgsP
#print axioms Found.Pnp2846.and_poly2
#print axioms Found.Pnp2846.w53g2_and
#print axioms Found.Pnp2846.lsum_cg
#print axioms Found.Pnp2846.zp_cg
#print axioms Found.Pnp2846.cnt2_one
#print axioms Found.Pnp2846.per_map
#print axioms Found.Pnp2846.even3_exp
