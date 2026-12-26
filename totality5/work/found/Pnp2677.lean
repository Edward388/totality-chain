/-
  T330 piece 2677. found/Pnp2677 -- H67 path (i), piece K6d-13k: under the hypothesis that HitL has polynomial-size
  circuits (an instance of NP_RM in P/poly, taken as a hypothesis, never an axiom), the counter's question is answered
  by circuits of size polynomial in the honest input length.
  The honest input hIn (Pnp2676) has length hInLen, an explicit sum in l L, n, m and the lengths of Q, D, s, t
  (len_hIn_eq). Every input of that length is answered by one circuit, so the circuit at length hInLen answers
  hitZ m (lL+1) (SxG (CdW n L L f) l L q) (s ++ t) for every q, s, t of the given lengths (circ_counter).
    * hInLen, len_hIn_eq, circ_counter.
  CIC dependence: none.
-/
import found.Pnp2676
namespace Found.Pnp2677
set_option autoImplicit false
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Pnp679 (Circ sizeC evalC rdW InPpoly)
open Found.Owf140 (enc_len)
open Found.Owf147 (tr_len)
open Found.Pnp2676 (hIn HitL)

/-- The length of the honest input. -/
def hInLen (l L n m q d s t : Nat) : Nat :=
  l * L + l * L + 2 + (l + l + 2 + ((n + 1) + (n + 1) + 2 + (L + L + 2 + q) + ((n + 1) + (n + 1) + 2 + (L + L + 2 + q)) + 2
    + (d + d + 2 + (m + m + 2 + (s + s + 2 + (t + t + 2 + 0))))))

theorem len_hIn_eq (l L n m : Nat) (Q D s t : List Bool) :
    (hIn l L n m Q D s t).length = hInLen l L n m Q.length D.length s.length t.length := by
  unfold hIn hInLen
  rw [enc_len, enc_len, enc_len, enc_len, enc_len, enc_len, enc_len, enc_len, enc_len, tr_len, tr_len, tr_len,
    tr_len, tr_len]
  rfl

/-- **The counter under the P/poly hypothesis.** -/
theorem circ_counter (hP : InPpoly HitL) : Exists fun e : Found.Pnp3.PE =>
    forall (n L l m : Nat) (f : List Bool -> Bool) (qd sl tl : Nat), Exists fun C : Circ => Exists fun o : Nat =>
      sizeC C <= Found.Pnp3.pe e (hInLen l L n m qd (l * L + 1) sl tl) /\
      forall (q : Prod (List (List Bool)) (List Bool)) (s t : List Bool),
        (Found.Pnp4.enc (tr (Found.Pnp2673.pairsOf f (q.1 ++ [q.2])).length)
          (Found.Pnp2629.pchain (Found.Pnp2673.pairsOf f (q.1 ++ [q.2])))).length = qd ->
        s.length = sl -> t.length = tl -> s.length = m * (l * L + 1) ->
        (rdW (evalC (Found.Pnp191.asg (hIn l L n m (Found.Pnp4.enc (tr (Found.Pnp2673.pairsOf f (q.1 ++ [q.2])).length)
            (Found.Pnp2629.pchain (Found.Pnp2673.pairsOf f (q.1 ++ [q.2])))) (false :: Found.Pnp2654.zs (l * L)) s t)) C) o = true <->
          Found.Pnp2644.hitZ m (l * L + 1) (Found.Pnp2663.SxG (Found.Pnp2665.CdW n L L f) l L q) (s ++ t) = true) :=
  match hP with
  | ⟨e, he⟩ => ⟨e, fun n L l m f qd sl tl =>
    match he (hInLen l L n m qd (l * L + 1) sl tl) with
    | ⟨C, o, hs, hv⟩ => ⟨C, o, hs, fun q s t hq h1 h2 hs' => by
        have hlen : (hIn l L n m (Found.Pnp4.enc (tr (Found.Pnp2673.pairsOf f (q.1 ++ [q.2])).length)
            (Found.Pnp2629.pchain (Found.Pnp2673.pairsOf f (q.1 ++ [q.2])))) (false :: Found.Pnp2654.zs (l * L)) s t).length =
            hInLen l L n m qd (l * L + 1) sl tl := by
          rw [len_hIn_eq, hq, h1, h2]
          show hInLen l L n m qd ((Found.Pnp2654.zs (l * L)).length + 1) sl tl = _
          rw [Found.Pnp2676.zs_len']
        rw [hv _ hlen]
        exact Found.Pnp2676.hit_HitL n L l m f q s t hs'⟩⟩

end Found.Pnp2677

#print axioms Found.Pnp2677.len_hIn_eq
#print axioms Found.Pnp2677.circ_counter
