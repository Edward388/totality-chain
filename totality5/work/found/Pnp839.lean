/-
  T330 piece 839. found/Pnp839 -- reading a wire of one copy (route (a)-3: in a violation
  circuit the check reads wire o of the j-th copy of the table circuit, at B + (j |C| + o)).

  nthF fs j is the j-th feed (a constant feed past the end). For j below the number of feeds and
  o below |C|, wire j |C| + o of the concatenated copy values is wire o of C run on the j-th feed
  (rdW_catW), and in a base circuit P followed by the copies it sits at |P| + (j |C| + o)
  (rdW_copies).
    * nthF; rdW_catW, rdW_copies.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp836

namespace Found.Pnp839

open Found.Pnp679 (Circ rdW rdV evalC)
open Found.Pnp775 (rdW_app_l rdW_app_r)
open Found.Pnp833 (FeedOK len_evalC)
open Found.Pnp836 (copies catW evalC_copies)

def nthF : List (Nat -> Sum Nat Nat) -> Nat -> (Nat -> Sum Nat Nat)
  | [], _ => fun _ => .inl 0
  | oj :: _, 0 => oj
  | _ :: fs, j + 1 => nthF fs j

theorem rdW_catW (x : Nat -> Bool) (vs0 : List Bool) (C : Circ) (o : Nat) (ho : o < C.length) :
    forall (fs : List (Nat -> Sum Nat Nat)) (j : Nat), j < fs.length ->
      rdW (catW x vs0 C fs) (j * C.length + o) = rdW (evalC (fun i => rdV x vs0 (nthF fs j i)) C) o
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | oj :: fs, 0, _ => by
    show rdW (evalC (fun i => rdV x vs0 (oj i)) C ++ catW x vs0 C fs) (0 * C.length + o) = _
    rw [Nat.zero_mul, Nat.zero_add]
    exact rdW_app_l _ _ o (by rw [len_evalC]; exact ho)
  | oj :: fs, j + 1, h => by
    show rdW (evalC (fun i => rdV x vs0 (oj i)) C ++ catW x vs0 C fs) ((j + 1) * C.length + o) = _
    have e : (j + 1) * C.length + o = (evalC (fun i => rdV x vs0 (oj i)) C).length + (j * C.length + o) := by
      rw [len_evalC, Nat.succ_mul, Nat.add_comm (j * C.length) C.length, Nat.add_assoc]
    rw [e, rdW_app_r]
    exact rdW_catW x vs0 C o ho fs j (Nat.lt_of_succ_lt_succ h)

theorem rdW_copies (x : Nat -> Bool) (P C : Circ) (fs : List (Nat -> Sum Nat Nat))
    (hf : forall oj, List.Mem oj fs -> FeedOK P.length oj) (j o : Nat) (hj : j < fs.length) (ho : o < C.length) :
    rdW (evalC x (P ++ copies C P.length fs)) (P.length + (j * C.length + o)) =
      rdW (evalC (fun i => rdV x (evalC x P) (nthF fs j i)) C) o := by
  rw [evalC_copies x P C fs hf, ← len_evalC x P, rdW_app_r]
  exact rdW_catW x (evalC x P) C o ho fs j hj

end Found.Pnp839

#print axioms Found.Pnp839.rdW_catW
#print axioms Found.Pnp839.rdW_copies
