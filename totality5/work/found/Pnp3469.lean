/-
  T330 piece 3469. found/Pnp3469 -- H67 route (i), near-linear decider, step (c4g-14c-8f-2d): every table is a source.
  The round loop of the decider (Pnp3459 loop_decP) keeps the truth table in the form srcF k f = (allBits k).map f
  (Pnp3455). Every list T of length 2^k has this form: split T into halves of length 2^(k-1) (Owf331 split_at), take
  functions f1, f2 for the halves and let f read the first bit to choose between them (tab_fun). So the setup block of
  the decider may put the input table itself into the source register, for yes and no instances alike.
    * map_mapC, tab_fun (split_at from Owf331).
  CIC dependence: none.
-/
import found.Pnp3455
import found.Pnp2585
import found.Pnp3048
import found.Owf331
namespace Found.Pnp3469
set_option autoImplicit false
open Found.Pnp8 (allBits mapC)
open Found.Pnp3455 (srcF)

theorem map_mapC (f : List Bool -> Bool) (b : Bool) : forall L : List (List Bool),
    (mapC b L).map f = L.map (fun v => f (b :: v))
  | [] => rfl
  | v :: L => congrArg (List.cons (f (b :: v))) (map_mapC f b L)

/-- **every table of length 2^k is the source srcF k f of some f.** -/
theorem tab_fun : forall (k : Nat) (T : List Bool), T.length = 2 ^ k -> Exists fun f : List Bool -> Bool => srcF k f = T
  | 0, [], h => absurd h (Nat.noConfusion)
  | 0, [b], _ => ⟨fun _ => b, rfl⟩
  | 0, _ :: _ :: T, h => by
    have h' : T.length + 1 + 1 = 1 := h
    exact absurd (Nat.succ.inj h') (Nat.noConfusion)
  | k + 1, T, h => by
    have h2 : T.length = 2 ^ k + 2 ^ k := by rw [h, ← Found.Pnp3048.two_pow]
    match Found.Owf331.split_at (2 ^ k) (2 ^ k) T h2 with
    | ⟨A, B, e, hA, hB⟩ =>
      match tab_fun k A hA, tab_fun k B hB with
      | ⟨f1, h1⟩, ⟨f2, h2'⟩ =>
        refine ⟨fun v => match v with
          | [] => false
          | b :: w => cond b (f2 w) (f1 w), ?_⟩
        show (mapC false (allBits k) ++ mapC true (allBits k)).map _ = T
        rw [Found.Pnp2585.map_app', map_mapC, map_mapC, e]
        exact congr (congrArg HAppend.hAppend h1) h2'

end Found.Pnp3469

#print axioms Found.Pnp3469.map_mapC
#print axioms Found.Pnp3469.tab_fun
