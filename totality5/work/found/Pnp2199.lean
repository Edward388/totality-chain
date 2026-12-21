/-
  T330 piece 2199. found/Pnp2199 -- the agreement count of a well-formed advice-bit input (4th cell, hNo
  step H10: on encU, the computed agreement count agr5 of Pnp2197 is the count of the codeword of G).

  An entry b of row a of a table of rows of length N is read at place a (N + 1) + 1 + b (tb_lk), so the
  table lookups of Pnp2186.rf_evI hold for both tables of encU. walk and agrH depend on their functions
  only through their values (walk_congr, agrH_congr). bitG5 is the codeword bit with the field-table
  evaluation evI; the computed bit bitC on the fields of encU is bitG5 (bitC_u), and agr5 on encU is the
  agreement count of bitG5 with the table tg (agr5_u).
    * row_get, tb_lk, walk_congr, agrH_congr, bitG5, vG5, bitC_u, agr5_u.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2198
import lib.Semi

namespace Found.Pnp2199

set_option autoImplicit false

open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Pnp261 (fET fET_enc)
open Found.Pnp2181 (sEkT sET sET_enc sEkT_encS)
open Found.Pnp2183 (lkAt)
open Found.Pnp2184 (rvO)
open Found.Pnp2186 (getI lkI evI cfIL evE evE_rf rf_evI hE cE)
open Found.Pnp2187 (binT)
open Found.Pnp2188 (dotB)
open Found.Pnp2189 (walk)
open Found.Pnp2190 (bitC vC bitC_walk)
open Found.Pnp2192 (agrH bitAt)
open Found.Pnp2193 (encL)
open Found.Pnp2196
open Found.Pnp2197 (agr5)
open Found.Pnp2198

theorem row_get : forall (row : List Nat) (X : List Bool) (b : Nat), b < row.length ->
    fET (sEkT b (encL row X)) = tr (getI 0 row b)
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | c :: _, X, 0, _ => fET_enc (tr c) _
  | _ :: row, X, b + 1, h => by
    show fET (sEkT (b + 1) (enc _ (encL row X))) = _
    rw [sEkT_encS]
    exact row_get row X b (Nat.lt_of_succ_lt_succ h)

theorem tb_lk (N : Nat) : forall (T : List (List Nat)) (r : List Bool) (a b : Nat), WfT N T -> a < T.length -> b < N ->
    lkAt 0 N a b (encTb T r) = lkI T a b
  | [], _, _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | row :: T, r, 0, b, hw, _, hb => by
    unfold lkAt
    have e : 0 + 0 * (N + 1) + 1 + b = b + 1 := by rw [Nat.zero_mul]; lib_nat
    rw [e]
    show (fET (sEkT (b + 1) (enc (tr row.length) (encL row (encTb T r))))).length = getI 0 row b
    rw [sEkT_encS, row_get row _ b (by rw [hw.1]; exact hb), Found.Owf147.tr_len]
  | row :: T, r, a + 1, b, hw, ha, hb => by
    unfold lkAt
    have e : 0 + (a + 1) * (N + 1) + 1 + b = (0 + a * (N + 1) + 1 + b) + row.length + 1 := by rw [hw.1]; lib_nat
    rw [e]
    show (fET (sEkT ((0 + a * (N + 1) + 1 + b) + row.length + 1) (encR row (encTb T r)))).length = lkI T a b
    rw [sEk_encR]
    exact tb_lk N T r a b hw.2 (Nat.lt_of_succ_lt_succ ha) hb

theorem walk_congr (B : Nat) (v v' : Nat -> Nat -> Bool) : forall (c s i : Nat),
    (forall s' j, s <= s' -> s' < s + c -> v s' j = v' s' j) -> walk B v s c i = walk B v' s c i
  | 0, _, _, _ => rfl
  | c + 1, s, i, h => by
    unfold walk
    cases Nat.decLt i B with
    | isTrue _ => exact h s i (Nat.le_refl s) (Nat.lt_of_lt_of_le (Nat.lt_succ_self s) (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le c)) s))
    | isFalse _ =>
      exact walk_congr B v v' c (s + 1) (i - B) (fun s' j h1 h2 => h s' j (Nat.le_trans (Nat.le_succ s) h1)
        (Nat.lt_of_lt_of_le h2 (Nat.le_of_eq (by lib_nat))))

theorem agrH_congr (f f' g : Nat -> Bool) (hf : forall j, f j = f' j) : forall (s n : Nat), agrH f g s n = agrH f' g s n
  | _, 0 => rfl
  | s, n + 1 => by
    show Found.Pnp2192.eqb (f s) (g s) + agrH f g (s + 1) n = Found.Pnp2192.eqb (f' s) (g s) + agrH f' g (s + 1) n
    rw [hf s, agrH_congr f f' g hf (s + 1) n]

/-- The codeword bit value at block r, place j. -/
def vG5 (t : Nat) (ta tm : List (List Nat)) (i0 i1 : Nat) (z : List Bool) (r j : Nat) : Bool :=
  dotB (rvO (binT (t + 1) j) []) (binT (t + 1) (evI ta tm i0 r (cfIL i0 i1 z)))

/-- The codeword bit. -/
def bitG5 (t N B : Nat) (ta tm : List (List Nat)) (i0 i1 : Nat) (z : List Bool) (i : Nat) : Bool :=
  walk B (vG5 t ta tm i0 i1 z) 0 N i

section
variable (t N B : Nat) (ta tm : List (List Nat)) (i0 i1 : Nat) (tg : List Bool) (K : Nat) (A : List Nat)
  (bs jb : List Bool) (hA : ta.length = N) (hwA : WfT N ta) (hM : tm.length = N) (hwM : WfT N tm)
  (hTA : forall a b, a < N -> b < N -> lkI ta a b < N) (hTM : forall a b, a < N -> b < N -> lkI tm a b < N)
  (h0 : i0 < N) (h1 : i1 < N)
include hA hwA hM hwM hTA hTM h0 h1

theorem bitC_u (w : List Bool) (i : Nat) :
    bitC (encTb ta (encTab tm (u3 i0 i1 tg K A bs jb))) (encTb tm (u3 i0 i1 tg K A bs jb)) t N i0 i1 w B i =
      bitG5 t N B ta tm i0 i1 w i := by
  rw [bitC_walk]
  unfold bitG5
  refine walk_congr B _ _ N 0 i (fun r j _ hr => ?_)
  rw [Nat.zero_add] at hr
  unfold vC vG5
  rw [evE_rf]
  have hAt : forall a b, a < N -> b < N -> lkAt 0 N a b (encTb ta (encTab tm (u3 i0 i1 tg K A bs jb))) = lkI ta a b :=
    fun a b ha hb => tb_lk N ta _ a b hwA (by rw [hA]; exact ha) hb
  have hMt : forall a b, a < N -> b < N -> lkAt 0 N a b (encTb tm (u3 i0 i1 tg K A bs jb)) = lkI tm a b :=
    fun a b ha hb => tb_lk N tm _ a b hwM (by rw [hM]; exact ha) hb
  rw [(rf_evI _ _ N r i0 i1 ta tm hAt hMt hTA hTM hr h0 h1 w).1]

theorem agr5_u (w : List Bool) :
    agr5 (encU t N B ta tm i0 i1 tg K A bs jb) w = agrH (bitG5 t N B ta tm i0 i1 w) (bitAt tg) 0 tg.length := by
  unfold agr5
  rw [u_uAo, u_uMo t N B ta tm i0 i1 tg K A bs jb hA hwA, u_fT, u_fN, u_fB,
    u_fi0 t N B ta tm i0 i1 tg K A bs jb hA hwA hM hwM, u_fi1 t N B ta tm i0 i1 tg K A bs jb hA hwA hM hwM,
    u_ftg t N B ta tm i0 i1 tg K A bs jb hA hwA hM hwM]
  exact agrH_congr _ _ _ (fun i => bitC_u t N B ta tm i0 i1 tg K A bs jb hA hwA hM hwM hTA hTM h0 h1 w i) 0 _

end

end Found.Pnp2199
#print axioms Found.Pnp2199.row_get
#print axioms Found.Pnp2199.tb_lk
#print axioms Found.Pnp2199.walk_congr
#print axioms Found.Pnp2199.agrH_congr
#print axioms Found.Pnp2199.vG5
#print axioms Found.Pnp2199.bitG5
#print axioms Found.Pnp2199.bitC_u
#print axioms Found.Pnp2199.agr5_u
