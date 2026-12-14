// Please, before you do anything else, add your names here:
// Group:    <Group number>
// Member 1: <Full name 1>: <Student number 1>
// Member 2: <Full name 2>: <Student number 2>

include "assignment.dfy"
 
module Submission refines Assignment {
  // Note that while you CAN remove this time limit, we will put it back when
  // we start grading. Please leave it in and use it as a guide. Submissions
  // that time out are considered wrong.
   @TimeLimit(60)
  method Search(F: (int, int) -> T, M: nat, N: nat, key: T)
    returns (m: nat, n: nat, ghost steps: nat)
    // contract copied here for your convenience 
    // requires reflexive(lte) && transitive(lte) && antisymmetric(lte)
    // requires monotonic(F, lte, M, N)
    // requires exists i, j :: inDomain(M, N, i, j) && F(i, j) == key
    // ensures inDomain(M, N, m, n)
    // ensures F(m, n) == key
    // ensures steps <= M + N + 1
  {
    m, n, steps := 0, N, 1;

    assert m >= 0 && n >=0;
    while F(m,n) != key
      invariant steps <= m + N - n + 1
      invariant 0 <= m <= M && 0 <= n <= N
      invariant exists i,j :: m <= i <= M && 0 <= j <= n && F(i,j) == key
      decreases M - m + n
    {
      if lte(F(m,n), key) {
        m := m + 1;
      } else {
        n := n - 1;
      }
      steps := steps + 1;
    }
    assert F(m,n) == key;
  }
}
