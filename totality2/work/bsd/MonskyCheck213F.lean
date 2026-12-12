/-
  bsd/MonskyCheck213F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 42401 ≤ n ≤ 42600, the lists of
  bsd/MonskyCheck213, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero213F   s₂(n) = 0 for every n in zeroList
    sel_pos213F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck213F
open MonskyCheck MonskyFast

def zeroList : List Nat := [42402, 42403, 42411, 42427, 42441, 42442, 42443, 42451, 42459, 42465, 42467, 42482, 42491, 42497, 42499, 42506, 42513, 42514, 42523, 42530, 42531, 42538, 42545, 42547, 42554, 42555, 42562, 42571, 42578, 42586, 42595]
def posList : List (Nat × Nat) := [(42401, 2), (42405, 1), (42406, 3), (42407, 1), (42409, 2), (42410, 2), (42413, 1), (42414, 1), (42415, 1), (42418, 2), (42421, 1), (42422, 1), (42423, 1), (42429, 1), (42430, 1), (42431, 1), (42433, 2), (42437, 1), (42438, 1), (42445, 1), (42446, 1), (42447, 1), (42449, 2), (42454, 1), (42455, 1), (42457, 2), (42458, 2), (42461, 1), (42463, 1), (42466, 4), (42469, 1), (42470, 1), (42473, 2), (42474, 2), (42477, 1), (42478, 1), (42479, 1), (42481, 2), (42485, 1), (42486, 5), (42487, 1), (42490, 2), (42493, 1), (42494, 1), (42495, 1), (42501, 1), (42502, 1), (42503, 1), (42505, 2), (42509, 1), (42510, 1), (42511, 3), (42515, 2), (42517, 1), (42518, 1), (42519, 1), (42521, 2), (42522, 2), (42526, 1), (42529, 2), (42533, 1), (42535, 1), (42537, 2), (42539, 2), (42541, 1), (42542, 1), (42546, 2), (42549, 1), (42551, 3), (42553, 2), (42557, 1), (42558, 1), (42559, 1), (42563, 2), (42565, 1), (42566, 1), (42567, 1), (42569, 2), (42573, 1), (42574, 1), (42577, 2), (42582, 1), (42583, 1), (42585, 2), (42587, 2), (42589, 1), (42590, 1), (42591, 1), (42593, 2), (42594, 2), (42599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero213F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos213F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck213F

#print axioms MonskyCheck213F.sel_zero213F
#print axioms MonskyCheck213F.sel_pos213F
