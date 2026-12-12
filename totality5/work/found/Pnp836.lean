/-
  T330 piece 836. found/Pnp836 -- many copies of one circuit fed from a base circuit (route (a)-3:
  the q reads of the described table inside a violation circuit, one copy of the table circuit per
  read position).

  copies B C fs places, for each feed oj in fs, a copy of C renamed by Pnp833.compG at the current
  wire count, starting from B. If every feed reads only inputs and wires below the base wire count
  B0 (FeedOK B0), running a base circuit P with B0 = |P| wires and then the copies gives the wires
  of P followed by, copy after copy, the wires of C run on the input fed by that copy's feed
  (evalC_copies). The copy count times |C| is the added length (len_copies).
    * copies, catW; len_copies, feed_mono, rdV_pre, rdV_congr, accC_congr, accC_copies, evalC_copies.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp833
import found.Pnp803

namespace Found.Pnp836

open Found.Pnp679 (Circ rdW rdV accC evalC len_accC evalC_app accC_app)
open Found.Pnp314 (evV)
open Found.Pnp830 (ev_congr)
open Found.Pnp833 (compG FeedOK accC_compG len_evalC)
open Found.Pnp763 (len_app')
open Found.Pnp803 (len_map'')

def copies (C : Circ) : Nat -> List (Nat -> Sum Nat Nat) -> Circ
  | _, [] => []
  | B, oj :: fs => compG B oj C ++ copies C (B + C.length) fs

/-- The concatenated wire values of the copies. -/
def catW (x : Nat -> Bool) (vs0 : List Bool) (C : Circ) : List (Nat -> Sum Nat Nat) -> List Bool
  | [] => []
  | oj :: fs => evalC (fun j => rdV x vs0 (oj j)) C ++ catW x vs0 C fs

theorem len_copies (C : Circ) : forall (B : Nat) (fs : List (Nat -> Sum Nat Nat)),
    (copies C B fs).length = fs.length * C.length
  | _, [] => (Nat.zero_mul _).symm
  | B, oj :: fs => by
    show (compG B oj C ++ copies C (B + C.length) fs).length = (fs.length + 1) * C.length
    rw [len_app', len_copies C _ fs, Nat.succ_mul, Nat.add_comm]
    show (fs.length * C.length) + (C.map _).length = _
    rw [len_map'']

theorem feed_mono (B B' : Nat) (oj : Nat -> Sum Nat Nat) (h : FeedOK B oj) (hB : B <= B') : FeedOK B' oj :=
  fun j w e => Nat.lt_of_lt_of_le (h j w e) hB

theorem rdV_pre (x : Nat -> Bool) (vs0 ws : List Bool) (oj : Nat -> Sum Nat Nat) (h : FeedOK vs0.length oj) (j : Nat) :
    rdV x (vs0 ++ ws) (oj j) = rdV x vs0 (oj j) :=
  Found.Pnp833.rdV_feed x vs0 ws oj h j

theorem rdV_congr (x y : Nat -> Bool) (hxy : forall i, x i = y i) (vs : List Bool) : forall v, rdV x vs v = rdV y vs v
  | .inl i => hxy i
  | .inr _ => rfl

theorem accC_congr (x y : Nat -> Bool) (hxy : forall i, x i = y i) : forall (vs : List Bool) (C : Circ), accC x vs C = accC y vs C
  | _, [] => rfl
  | vs, g :: C => by
    show accC x (vs ++ [evV (rdV x vs) g]) C = accC y (vs ++ [evV (rdV y vs) g]) C
    rw [ev_congr _ _ (rdV_congr x y hxy vs) g]
    exact accC_congr x y hxy _ C

theorem accC_copies (x : Nat -> Bool) (C : Circ) (vs0 : List Bool) :
    forall (fs : List (Nat -> Sum Nat Nat)) (ws : List Bool), (forall oj, List.Mem oj fs -> FeedOK vs0.length oj) ->
      accC x (vs0 ++ ws) (copies C (vs0 ++ ws).length fs) = vs0 ++ (ws ++ catW x vs0 C fs)
  | [], ws, _ => by
    show vs0 ++ ws = vs0 ++ (ws ++ [])
    rw [Found.Pnp785.app_nil']
  | oj :: fs, ws, hf => by
    show accC x (vs0 ++ ws) (compG (vs0 ++ ws).length oj C ++ copies C ((vs0 ++ ws).length + C.length) fs) =
      vs0 ++ (ws ++ (evalC (fun j => rdV x vs0 (oj j)) C ++ catW x vs0 C fs))
    rw [accC_app]
    have h0 : FeedOK vs0.length oj := hf oj (List.Mem.head _)
    have h1 : FeedOK (vs0 ++ ws).length oj :=
      feed_mono _ _ oj h0 (by rw [len_app']; exact Nat.le_add_right _ _)
    have e1 := accC_compG x (vs0 ++ ws) oj h1 C []
    rw [Found.Pnp785.app_nil'] at e1
    rw [e1]
    have e2 : accC (fun j => rdV x (vs0 ++ ws) (oj j)) [] C = evalC (fun j => rdV x vs0 (oj j)) C :=
      accC_congr _ _ (rdV_pre x vs0 ws oj h0) [] C
    rw [e2, Found.Owf140.app_assoc']
    have e3 : (vs0 ++ ws).length + C.length = (vs0 ++ (ws ++ evalC (fun j => rdV x vs0 (oj j)) C)).length := by
      rw [len_app', len_app', len_app', len_evalC, Nat.add_assoc]
    rw [e3, accC_copies x C vs0 fs _ (fun oj' hm => hf oj' (List.Mem.tail _ hm)), Found.Owf140.app_assoc']

theorem evalC_copies (x : Nat -> Bool) (P C : Circ) (fs : List (Nat -> Sum Nat Nat))
    (hf : forall oj, List.Mem oj fs -> FeedOK P.length oj) :
    evalC x (P ++ copies C P.length fs) = evalC x P ++ catW x (evalC x P) C fs := by
  rw [evalC_app]
  have hl := len_evalC x P
  have hf' : forall oj, List.Mem oj fs -> FeedOK (evalC x P).length oj := fun oj hm => by rw [hl]; exact hf oj hm
  have := accC_copies x C (evalC x P) fs [] hf'
  rw [Found.Pnp785.app_nil', hl] at this
  exact this

end Found.Pnp836

#print axioms Found.Pnp836.len_copies
#print axioms Found.Pnp836.feed_mono
#print axioms Found.Pnp836.rdV_pre
#print axioms Found.Pnp836.rdV_congr
#print axioms Found.Pnp836.accC_congr
#print axioms Found.Pnp836.accC_copies
#print axioms Found.Pnp836.evalC_copies
