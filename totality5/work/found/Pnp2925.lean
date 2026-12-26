/-
  T330 piece 2925. found/Pnp2925 -- cell 3, step C2e-5a: one level of the satF arithmetic, first half.
  LV (231 instructions) runs one level of Pnp2923 on registers: the constants of the level (notL M, D, a zero word,
  notL (H + 1), M) are words on the list register 31. Phase 1 (lv1, 0 -> 48): notL M goes to 40 (most significant bit
  on top, as modP wants), D to 33, the adder puts z + D (z on 30) onto 29 turned over, and the zero word goes to R = 21.
  Phase 2 (lv2, 48 -> 123): the division loop modP (Pnp2922) leaves R = r1 ++ [false] with val r1 = modM M 0 u, and 40
  is emptied. The comparison and the choice are Pnp2926.
    * LV, the fragment lemmas fW40 ... fA3, rev_rep, val_rep0, rep_last, lv1, lv2.
  CIC dependence: none.
-/
import found.Pnp2880
import found.Pnp2907
import found.Pnp2920
import found.Pnp2922
import found.Pnp2903
import lib.Semi
namespace Found.Pnp2925
set_option autoImplicit false
open Found.Pnp20 (Ins upd nthI revApp upd_same upd_other)
open Found.Pnp2879 (RunsI runsI_seq run1I_jmp run1I_pop0 run1I_pop1 run1I_popE run1I_push)
open Found.Pnp2882 (shiftL)
open Found.Pnp2883 (FragAt fragAt_head fragAt_skip runsI_fragI)
open Found.Pnp2869 (rep)
open Found.Pnp2872 (addBits addP)
open Found.Pnp2873 (bv val)
open Found.Pnp2876 (encW wmvP)
open Found.Pnp2880 (wmv_run)
open Found.Pnp2881 (add_run)
open Found.Pnp2907 (clr_run rep_snoc)
open Found.Pnp2917 (notL)
open Found.Pnp2918 (mv1_run mv2_run)
open Found.Pnp2920 (rr rr0 lenR app_nil')
open Found.Pnp2922 (modP modM mod_run)

/-- **one level of the satF arithmetic; exit 231.** -/
def LV : List Ins :=
  shiftL 0 (wmvP 31 40) ++
  (shiftL 7 (wmvP 31 32) ++
  ([.pop 32 19 15 17, .push 33 false, .jmp 14, .push 33 true, .jmp 14] ++
  (shiftL 19 (addP 30 33 29) ++
  (shiftL 41 (wmvP 31 21) ++
  (shiftL 48 (Found.Pnp2922.modP) ++
  ([.pop 40 123 122 122] ++
  ([.pop 21 130 124 127, .push 34 false, .push 35 false, .jmp 123, .push 34 true, .push 35 true, .jmp 123] ++
  ([.pop 34 135 131 133, .push 36 false, .jmp 130, .push 36 true, .jmp 130] ++
  (shiftL 135 (wmvP 31 38) ++
  ([.pop 38 147 143 145, .push 39 false, .jmp 142, .push 39 true, .jmp 142] ++
  ([.jmp 159] ++
  (shiftL 148 (addP 36 39 41) ++
  ([.pop 41 171 171 186] ++
  ([.pop 41 172 171 171] ++
  (shiftL 172 (wmvP 31 42) ++
  ([.pop 42 180 179 179] ++
  ([.pop 35 185 181 183, .push 30 false, .jmp 180, .push 30 true, .jmp 180] ++
  ([.jmp 231] ++
  ([.pop 41 187 186 186] ++
  (shiftL 187 (wmvP 31 42) ++
  ([.pop 42 199 195 197, .push 43 false, .jmp 194, .push 43 true, .jmp 194] ++
  ([.pop 35 204 200 202, .push 44 false, .jmp 199, .push 44 true, .jmp 199] ++
  (shiftL 204 (addP 44 43 45) ++
  ([.pop 45 231 227 229, .push 30 false, .jmp 226, .push 30 true, .jmp 226] ++
  ([])))))))))))))))))))))))))

set_option maxRecDepth 8000 in
theorem fW40 : Found.Pnp21.Frag LV 0 (wmvP 31 40) := (fragAt_head 0 (wmvP 31 40) _)

set_option maxRecDepth 8000 in
theorem fW32 : Found.Pnp21.Frag LV 7 (wmvP 31 32) := (fragAt_skip (shiftL 0 (wmvP 31 40)) _ 0 7 (wmvP 31 32) (fragAt_head 7 (wmvP 31 32) _))

set_option maxRecDepth 8000 in
theorem fA1 : Found.Pnp21.Frag LV 19 (addP 30 33 29) := (fragAt_skip (shiftL 0 (wmvP 31 40)) _ 12 19 (addP 30 33 29) (fragAt_skip (shiftL 7 (wmvP 31 32)) _ 5 19 (addP 30 33 29) (fragAt_skip ([.pop 32 19 15 17, .push 33 false, .jmp 14, .push 33 true, .jmp 14]) _ 0 19 (addP 30 33 29) (fragAt_head 19 (addP 30 33 29) _))))

set_option maxRecDepth 8000 in
theorem fW21 : Found.Pnp21.Frag LV 41 (wmvP 31 21) := (fragAt_skip (shiftL 0 (wmvP 31 40)) _ 34 41 (wmvP 31 21) (fragAt_skip (shiftL 7 (wmvP 31 32)) _ 27 41 (wmvP 31 21) (fragAt_skip ([.pop 32 19 15 17, .push 33 false, .jmp 14, .push 33 true, .jmp 14]) _ 22 41 (wmvP 31 21) (fragAt_skip (shiftL 19 (addP 30 33 29)) _ 0 41 (wmvP 31 21) (fragAt_head 41 (wmvP 31 21) _)))))

set_option maxRecDepth 8000 in
theorem fMod : Found.Pnp21.Frag LV 48 (Found.Pnp2922.modP) := (fragAt_skip (shiftL 0 (wmvP 31 40)) _ 41 48 (Found.Pnp2922.modP) (fragAt_skip (shiftL 7 (wmvP 31 32)) _ 34 48 (Found.Pnp2922.modP) (fragAt_skip ([.pop 32 19 15 17, .push 33 false, .jmp 14, .push 33 true, .jmp 14]) _ 29 48 (Found.Pnp2922.modP) (fragAt_skip (shiftL 19 (addP 30 33 29)) _ 7 48 (Found.Pnp2922.modP) (fragAt_skip (shiftL 41 (wmvP 31 21)) _ 0 48 (Found.Pnp2922.modP) (fragAt_head 48 (Found.Pnp2922.modP) _))))))

set_option maxRecDepth 8000 in
theorem fW38 : Found.Pnp21.Frag LV 135 (wmvP 31 38) := (fragAt_skip (shiftL 0 (wmvP 31 40)) _ 128 135 (wmvP 31 38) (fragAt_skip (shiftL 7 (wmvP 31 32)) _ 121 135 (wmvP 31 38) (fragAt_skip ([.pop 32 19 15 17, .push 33 false, .jmp 14, .push 33 true, .jmp 14]) _ 116 135 (wmvP 31 38) (fragAt_skip (shiftL 19 (addP 30 33 29)) _ 94 135 (wmvP 31 38) (fragAt_skip (shiftL 41 (wmvP 31 21)) _ 87 135 (wmvP 31 38) (fragAt_skip (shiftL 48 (Found.Pnp2922.modP)) _ 13 135 (wmvP 31 38) (fragAt_skip ([.pop 40 123 122 122]) _ 12 135 (wmvP 31 38) (fragAt_skip ([.pop 21 130 124 127, .push 34 false, .push 35 false, .jmp 123, .push 34 true, .push 35 true, .jmp 123]) _ 5 135 (wmvP 31 38) (fragAt_skip ([.pop 34 135 131 133, .push 36 false, .jmp 130, .push 36 true, .jmp 130]) _ 0 135 (wmvP 31 38) (fragAt_head 135 (wmvP 31 38) _))))))))))

set_option maxRecDepth 8000 in
theorem fA2 : Found.Pnp21.Frag LV 148 (addP 36 39 41) := (fragAt_skip (shiftL 0 (wmvP 31 40)) _ 141 148 (addP 36 39 41) (fragAt_skip (shiftL 7 (wmvP 31 32)) _ 134 148 (addP 36 39 41) (fragAt_skip ([.pop 32 19 15 17, .push 33 false, .jmp 14, .push 33 true, .jmp 14]) _ 129 148 (addP 36 39 41) (fragAt_skip (shiftL 19 (addP 30 33 29)) _ 107 148 (addP 36 39 41) (fragAt_skip (shiftL 41 (wmvP 31 21)) _ 100 148 (addP 36 39 41) (fragAt_skip (shiftL 48 (Found.Pnp2922.modP)) _ 26 148 (addP 36 39 41) (fragAt_skip ([.pop 40 123 122 122]) _ 25 148 (addP 36 39 41) (fragAt_skip ([.pop 21 130 124 127, .push 34 false, .push 35 false, .jmp 123, .push 34 true, .push 35 true, .jmp 123]) _ 18 148 (addP 36 39 41) (fragAt_skip ([.pop 34 135 131 133, .push 36 false, .jmp 130, .push 36 true, .jmp 130]) _ 13 148 (addP 36 39 41) (fragAt_skip (shiftL 135 (wmvP 31 38)) _ 6 148 (addP 36 39 41) (fragAt_skip ([.pop 38 147 143 145, .push 39 false, .jmp 142, .push 39 true, .jmp 142]) _ 1 148 (addP 36 39 41) (fragAt_skip ([.jmp 159]) _ 0 148 (addP 36 39 41) (fragAt_head 148 (addP 36 39 41) _)))))))))))))

set_option maxRecDepth 8000 in
theorem fW42a : Found.Pnp21.Frag LV 172 (wmvP 31 42) := (fragAt_skip (shiftL 0 (wmvP 31 40)) _ 165 172 (wmvP 31 42) (fragAt_skip (shiftL 7 (wmvP 31 32)) _ 158 172 (wmvP 31 42) (fragAt_skip ([.pop 32 19 15 17, .push 33 false, .jmp 14, .push 33 true, .jmp 14]) _ 153 172 (wmvP 31 42) (fragAt_skip (shiftL 19 (addP 30 33 29)) _ 131 172 (wmvP 31 42) (fragAt_skip (shiftL 41 (wmvP 31 21)) _ 124 172 (wmvP 31 42) (fragAt_skip (shiftL 48 (Found.Pnp2922.modP)) _ 50 172 (wmvP 31 42) (fragAt_skip ([.pop 40 123 122 122]) _ 49 172 (wmvP 31 42) (fragAt_skip ([.pop 21 130 124 127, .push 34 false, .push 35 false, .jmp 123, .push 34 true, .push 35 true, .jmp 123]) _ 42 172 (wmvP 31 42) (fragAt_skip ([.pop 34 135 131 133, .push 36 false, .jmp 130, .push 36 true, .jmp 130]) _ 37 172 (wmvP 31 42) (fragAt_skip (shiftL 135 (wmvP 31 38)) _ 30 172 (wmvP 31 42) (fragAt_skip ([.pop 38 147 143 145, .push 39 false, .jmp 142, .push 39 true, .jmp 142]) _ 25 172 (wmvP 31 42) (fragAt_skip ([.jmp 159]) _ 24 172 (wmvP 31 42) (fragAt_skip (shiftL 148 (addP 36 39 41)) _ 2 172 (wmvP 31 42) (fragAt_skip ([.pop 41 171 171 186]) _ 1 172 (wmvP 31 42) (fragAt_skip ([.pop 41 172 171 171]) _ 0 172 (wmvP 31 42) (fragAt_head 172 (wmvP 31 42) _))))))))))))))))

set_option maxRecDepth 8000 in
theorem fW42b : Found.Pnp21.Frag LV 187 (wmvP 31 42) := (fragAt_skip (shiftL 0 (wmvP 31 40)) _ 180 187 (wmvP 31 42) (fragAt_skip (shiftL 7 (wmvP 31 32)) _ 173 187 (wmvP 31 42) (fragAt_skip ([.pop 32 19 15 17, .push 33 false, .jmp 14, .push 33 true, .jmp 14]) _ 168 187 (wmvP 31 42) (fragAt_skip (shiftL 19 (addP 30 33 29)) _ 146 187 (wmvP 31 42) (fragAt_skip (shiftL 41 (wmvP 31 21)) _ 139 187 (wmvP 31 42) (fragAt_skip (shiftL 48 (Found.Pnp2922.modP)) _ 65 187 (wmvP 31 42) (fragAt_skip ([.pop 40 123 122 122]) _ 64 187 (wmvP 31 42) (fragAt_skip ([.pop 21 130 124 127, .push 34 false, .push 35 false, .jmp 123, .push 34 true, .push 35 true, .jmp 123]) _ 57 187 (wmvP 31 42) (fragAt_skip ([.pop 34 135 131 133, .push 36 false, .jmp 130, .push 36 true, .jmp 130]) _ 52 187 (wmvP 31 42) (fragAt_skip (shiftL 135 (wmvP 31 38)) _ 45 187 (wmvP 31 42) (fragAt_skip ([.pop 38 147 143 145, .push 39 false, .jmp 142, .push 39 true, .jmp 142]) _ 40 187 (wmvP 31 42) (fragAt_skip ([.jmp 159]) _ 39 187 (wmvP 31 42) (fragAt_skip (shiftL 148 (addP 36 39 41)) _ 17 187 (wmvP 31 42) (fragAt_skip ([.pop 41 171 171 186]) _ 16 187 (wmvP 31 42) (fragAt_skip ([.pop 41 172 171 171]) _ 15 187 (wmvP 31 42) (fragAt_skip (shiftL 172 (wmvP 31 42)) _ 8 187 (wmvP 31 42) (fragAt_skip ([.pop 42 180 179 179]) _ 7 187 (wmvP 31 42) (fragAt_skip ([.pop 35 185 181 183, .push 30 false, .jmp 180, .push 30 true, .jmp 180]) _ 2 187 (wmvP 31 42) (fragAt_skip ([.jmp 231]) _ 1 187 (wmvP 31 42) (fragAt_skip ([.pop 41 187 186 186]) _ 0 187 (wmvP 31 42) (fragAt_head 187 (wmvP 31 42) _)))))))))))))))))))))

set_option maxRecDepth 8000 in
theorem fA3 : Found.Pnp21.Frag LV 204 (addP 44 43 45) := (fragAt_skip (shiftL 0 (wmvP 31 40)) _ 197 204 (addP 44 43 45) (fragAt_skip (shiftL 7 (wmvP 31 32)) _ 190 204 (addP 44 43 45) (fragAt_skip ([.pop 32 19 15 17, .push 33 false, .jmp 14, .push 33 true, .jmp 14]) _ 185 204 (addP 44 43 45) (fragAt_skip (shiftL 19 (addP 30 33 29)) _ 163 204 (addP 44 43 45) (fragAt_skip (shiftL 41 (wmvP 31 21)) _ 156 204 (addP 44 43 45) (fragAt_skip (shiftL 48 (Found.Pnp2922.modP)) _ 82 204 (addP 44 43 45) (fragAt_skip ([.pop 40 123 122 122]) _ 81 204 (addP 44 43 45) (fragAt_skip ([.pop 21 130 124 127, .push 34 false, .push 35 false, .jmp 123, .push 34 true, .push 35 true, .jmp 123]) _ 74 204 (addP 44 43 45) (fragAt_skip ([.pop 34 135 131 133, .push 36 false, .jmp 130, .push 36 true, .jmp 130]) _ 69 204 (addP 44 43 45) (fragAt_skip (shiftL 135 (wmvP 31 38)) _ 62 204 (addP 44 43 45) (fragAt_skip ([.pop 38 147 143 145, .push 39 false, .jmp 142, .push 39 true, .jmp 142]) _ 57 204 (addP 44 43 45) (fragAt_skip ([.jmp 159]) _ 56 204 (addP 44 43 45) (fragAt_skip (shiftL 148 (addP 36 39 41)) _ 34 204 (addP 44 43 45) (fragAt_skip ([.pop 41 171 171 186]) _ 33 204 (addP 44 43 45) (fragAt_skip ([.pop 41 172 171 171]) _ 32 204 (addP 44 43 45) (fragAt_skip (shiftL 172 (wmvP 31 42)) _ 25 204 (addP 44 43 45) (fragAt_skip ([.pop 42 180 179 179]) _ 24 204 (addP 44 43 45) (fragAt_skip ([.pop 35 185 181 183, .push 30 false, .jmp 180, .push 30 true, .jmp 180]) _ 19 204 (addP 44 43 45) (fragAt_skip ([.jmp 231]) _ 18 204 (addP 44 43 45) (fragAt_skip ([.pop 41 187 186 186]) _ 17 204 (addP 44 43 45) (fragAt_skip (shiftL 187 (wmvP 31 42)) _ 10 204 (addP 44 43 45) (fragAt_skip ([.pop 42 199 195 197, .push 43 false, .jmp 194, .push 43 true, .jmp 194]) _ 5 204 (addP 44 43 45) (fragAt_skip ([.pop 35 204 200 202, .push 44 false, .jmp 199, .push 44 true, .jmp 199]) _ 0 204 (addP 44 43 45) (fragAt_head 204 (addP 44 43 45) _))))))))))))))))))))))))

theorem rev_rep (b : Bool) : forall (n : Nat) (a : List Bool), revApp (rep n b) a = rep n b ++ a
  | 0, _ => rfl
  | n + 1, a => by
    show revApp (rep n b) (b :: a) = b :: (rep n b ++ a)
    rw [rev_rep b n (b :: a), rep_snoc]

theorem val_rep0 : forall (n : Nat), val (rep n false) = 0
  | 0 => rfl
  | n + 1 => by
    show 0 + 2 * val (rep n false) = 0
    rw [val_rep0 n]

theorem rep_last (W : Nat) : revApp (rep (W + 1) false) [] = rep W false ++ [false] := by
  rw [rev_rep, app_nil']
  show false :: rep W false = rep W false ++ [false]
  rw [rep_snoc, app_nil']

/-- **Phase 1: constants out of the list, z + D onto 29, the zero word onto R.** -/
theorem lv1 (nm d zr z rest : List Bool) (hl : z.length = d.length) (x : Nat -> List Bool)
    (h31 : x 31 = encW nm ++ (encW d ++ (encW zr ++ rest))) (h40 : x 40 = []) (h32 : x 32 = []) (h33 : x 33 = [])
    (h29 : x 29 = []) (h21 : x 21 = []) (h30 : x 30 = z) :
    Exists fun y : Nat -> List Bool =>
      RunsI LV ((4 * nm.length + 2) + (4 * d.length + 2) + (3 * d.length + 1) + (4 * z.length + 1) +
        (4 * zr.length + 2)) 0 x 48 y /\
      y 31 = rest /\ y 40 = revApp nm [] /\ y 29 = revApp (addBits false z d) [] /\ y 21 = revApp zr [] /\
      y 30 = [] /\ y 32 = [] /\ y 33 = [] /\
      (forall i, Nat.beq i 21 = false -> Nat.beq i 29 = false -> Nat.beq i 30 = false -> Nat.beq i 31 = false ->
        Nat.beq i 32 = false -> Nat.beq i 33 = false -> Nat.beq i 40 = false -> y i = x i) := by
  have ⟨y1, q1, a31, a40, aO⟩ := wmv_run 31 40 rfl nm _ [] x h31 h40
  have q1' := runsI_fragI LV 0 (wmvP 31 40) fW40 _ 0 7 x y1 q1
  have ⟨y2, q2, b31, b32, bO⟩ := wmv_run 31 32 rfl d _ [] y1 a31 ((aO 32 rfl rfl).trans h32)
  have q2' := runsI_fragI LV 7 (wmvP 31 32) fW32 _ 0 7 y1 y2 q2
  have ⟨y3, q3, c32, c33, cO⟩ := mv1_run LV 14 32 33 rfl rfl rfl rfl rfl rfl _ y2 b32
  rw [bO 33 rfl rfl, aO 33 rfl rfl, h33, rr0] at c33
  have e30 : y3 30 = z := (cO 30 rfl rfl).trans ((bO 30 rfl rfl).trans ((aO 30 rfl rfl).trans h30))
  have e29 : y3 29 = [] := (cO 29 rfl rfl).trans ((bO 29 rfl rfl).trans ((aO 29 rfl rfl).trans h29))
  have ⟨y4, q4, d29, d30, d33, dO⟩ := add_run 30 33 29 rfl rfl rfl z d false [] y3 hl e30 c33 e29
  have q4' := runsI_fragI LV 19 (addP 30 33 29) fA1 _ 0 22 y3 y4 q4
  have e31 : y4 31 = encW zr ++ rest := (dO 31 rfl rfl rfl).trans ((cO 31 rfl rfl).trans b31)
  have e21 : y4 21 = [] := (dO 21 rfl rfl rfl).trans ((cO 21 rfl rfl).trans ((bO 21 rfl rfl).trans
    ((aO 21 rfl rfl).trans h21)))
  have ⟨y5, q5, f31, f21, fO⟩ := wmv_run 31 21 rfl zr rest [] y4 e31 e21
  have q5' := runsI_fragI LV 41 (wmvP 31 21) fW21 _ 0 7 y4 y5 q5
  have all := runsI_seq _ _ _ 0 41 48 x y4 y5 (runsI_seq _ _ _ 0 19 41 x y3 y4
    (runsI_seq _ _ _ 0 14 19 x y2 y3 (runsI_seq _ _ _ 0 7 14 x y1 y2 q1' q2') q3) q4') q5'
  rw [lenR] at all
  refine ⟨y5, all, f31, ?_, ?_, f21, ?_, ?_, ?_, ?_⟩
  · rw [fO 40 rfl rfl, dO 40 rfl rfl rfl, cO 40 rfl rfl, bO 40 rfl rfl]; exact a40
  · rw [fO 29 rfl rfl]; exact d29
  · rw [fO 30 rfl rfl]; exact d30
  · rw [fO 32 rfl rfl, dO 32 rfl rfl rfl]; exact c32
  · rw [fO 33 rfl rfl]; exact d33
  · intro i i21 i29 i30 i31 i32 i33 i40
    rw [fO i i31 i21, dO i i30 i33 i29, cO i i32 i33, bO i i31 i32, aO i i31 i40]

/-- **Phase 2: the division loop, then 40 emptied.** -/
theorem lv2 (W : Nat) (M : List Bool) (hM : M.length = W + 1) (hm : val M < 2 ^ W) (hm0 : 0 < val M)
    (u : List Bool) (x : Nat -> List Bool) (h29 : x 29 = u) (h21 : x 21 = rep W false ++ [false])
    (h22 : x 22 = []) (h23 : x 23 = []) (h24 : x 24 = []) (h25 : x 25 = []) (h26 : x 26 = []) (h27 : x 27 = [])
    (h40 : x 40 = revApp (notL M) []) :
    Exists fun n : Nat => Exists fun y : Nat -> List Bool => Exists fun r1 : List Bool =>
      n <= u.length * (25 * W + 42) + 1 + ((revApp (notL M) []).length + 1) /\ RunsI LV n 48 x 123 y /\
      y 21 = r1 ++ [false] /\ r1.length = W /\ val r1 = modM (val M) 0 u /\ y 29 = [] /\ y 40 = [] /\
      y 22 = [] /\ y 23 = [] /\ y 24 = [] /\ y 25 = [] /\ y 26 = [] /\ y 27 = [] /\
      (forall i, Nat.beq i 21 = false -> Nat.beq i 22 = false -> Nat.beq i 23 = false -> Nat.beq i 24 = false ->
        Nat.beq i 25 = false -> Nat.beq i 26 = false -> Nat.beq i 27 = false -> Nat.beq i 29 = false ->
        Nat.beq i 40 = false -> y i = x i) := by
  have hr : (rep W false).length = W := Found.Pnp2903.len_rep W
  have hv : val (rep W false) < val M := by rw [val_rep0]; exact hm0
  have ⟨n1, y1, r1, hn1, q1, a21, a1l, av, a29, a22, a23, a24, a25, a26, a27, a40, aO⟩ :=
    mod_run W M hM hm u (rep W false) x h29 h21 hr hv h22 h23 h24 h25 h26 h27 h40
  have q1' := runsI_fragI LV 48 modP fMod _ 0 74 x y1 q1
  have ⟨y2, q2, b40, bO⟩ := clr_run LV 122 40 rfl _ y1 (a40.trans h40)
  rw [val_rep0] at av
  refine ⟨n1 + ((revApp (notL M) []).length + 1), y2, r1, Nat.add_le_add_right hn1 _,
    runsI_seq _ _ _ 48 122 123 x y1 y2 q1' q2, ?_, a1l, av, ?_, b40, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [bO 21 rfl]; exact a21
  · rw [bO 29 rfl]; exact a29
  · rw [bO 22 rfl]; exact a22
  · rw [bO 23 rfl]; exact a23
  · rw [bO 24 rfl]; exact a24
  · rw [bO 25 rfl]; exact a25
  · rw [bO 26 rfl]; exact a26
  · rw [bO 27 rfl]; exact a27
  · intro i i21 i22 i23 i24 i25 i26 i27 i29 i40
    rw [bO i i40, aO i i21 i22 i23 i24 i25 i26 i27 i29 i40]

end Found.Pnp2925

#print axioms Found.Pnp2925.fW40
#print axioms Found.Pnp2925.fW32
#print axioms Found.Pnp2925.fA1
#print axioms Found.Pnp2925.fW21
#print axioms Found.Pnp2925.fMod
#print axioms Found.Pnp2925.fW38
#print axioms Found.Pnp2925.fA2
#print axioms Found.Pnp2925.fW42a
#print axioms Found.Pnp2925.fW42b
#print axioms Found.Pnp2925.fA3
#print axioms Found.Pnp2925.rev_rep
#print axioms Found.Pnp2925.val_rep0
#print axioms Found.Pnp2925.rep_last
#print axioms Found.Pnp2925.lv1
#print axioms Found.Pnp2925.lv2
