/-
  T330 piece 3601. found/Pnp3601 -- H67 route (i), step 8f-7g (path P6): the hash hit as an existential.
  The single-seed hash test hitZ m n S z (Pnp2644) is true exactly when some x in S hashes under the seed part of z to
  the target part of z (hit_iff). When membership in S is a Boolean test P (as for the padded code sets, Pnp3600),
  this is an existential over strings checked by P and one hash comparison (hit_test). With the shifts of Pnp3597 this
  gives the approximate count as exists-forall-exists over strings, with a polynomial-time matrix.
    * nz_of_beq, hit_iff, hit_test.
  CIC dependence: none.
-/
import found.Pnp3598
import found.Pnp2644
namespace Found.Pnp3601
set_option autoImplicit false
open Found.Pnp8 (InL)
open Found.Owf1 (count beqL)
open Found.Pnp2644 (hitZ missZ)

theorem nz_of_beq (c : Nat) (h : (!(Nat.beq c 0)) = true) : 0 < c := by
  cases c with
  | zero => exact Bool.noConfusion h
  | succ k => exact Nat.succ_pos k

theorem hit_iff (m n : Nat) (S : List (List Bool)) (z : List Bool) :
    hitZ m n S z = true <-> Exists fun x => InL x S /\
      beqL (Found.Owf20.rT m x (List.take (m * n) z)) (List.drop (m * n) z) = true := by
  constructor
  · intro h
    exact Found.Pnp3598.cnt_pos _ S (nz_of_beq _ h)
  · intro ⟨x, hx, hb⟩
    have hp := Found.Pnp3598.pos_cnt (fun x' => beqL (Found.Owf20.rT m x' (List.take (m * n) z)) (List.drop (m * n) z))
      S x hx hb
    show (!(Nat.beq (count _ S) 0)) = true
    cases e : count (fun x' => beqL (Found.Owf20.rT m x' (List.take (m * n) z)) (List.drop (m * n) z)) S with
    | zero => rw [e] at hp; exact absurd hp (Nat.lt_irrefl 0)
    | succ k => rfl

/-- **with a Boolean membership test P of S, a hit is an existential checked by P and one comparison.** -/
theorem hit_test (m n : Nat) (S : List (List Bool)) (P : List Bool -> Bool)
    (h1 : forall x, InL x S -> P x = true) (h2 : forall x, P x = true -> InL x S) (z : List Bool) :
    hitZ m n S z = true <-> Exists fun x => (P x && beqL (Found.Owf20.rT m x (List.take (m * n) z))
      (List.drop (m * n) z)) = true := by
  constructor
  · intro h
    match (hit_iff m n S z).1 h with
    | ⟨x, hx, hb⟩ => exact ⟨x, by rw [h1 x hx, hb]; rfl⟩
  · intro ⟨x, hx⟩
    have hp : P x = true := by
      cases e : P x with
      | true => rfl
      | false => rw [e] at hx; exact Bool.noConfusion hx
    have hb : beqL (Found.Owf20.rT m x (List.take (m * n) z)) (List.drop (m * n) z) = true := by
      rw [hp] at hx; exact hx
    exact (hit_iff m n S z).2 ⟨x, h2 x hp, hb⟩

end Found.Pnp3601

#print axioms Found.Pnp3601.nz_of_beq
#print axioms Found.Pnp3601.hit_iff
#print axioms Found.Pnp3601.hit_test
