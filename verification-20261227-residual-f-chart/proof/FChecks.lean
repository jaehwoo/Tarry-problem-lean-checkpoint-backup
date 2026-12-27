import FData

/-! Integer LU witnesses and row equalities for each complete residual f minor. -/

namespace PaperI.IntegerRows.ResidualM5
abbrev n : ℕ := 34
def A : List Vec := [[1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 1296, 0, 0, 0, 0, 2592, 3888, 5184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 1296, 0, 0, 0, 0, 5184, 15552, 41472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 1296, 0, 0, 0, 0, 7776, 34992, 139968, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 1296, 1296, 1296, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 2592, 5184, 10368, 20736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 3888, 11664, 34992, 104976, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 5184, 20736, 82944, 331776, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 1296, 1296, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 2592, 5184, 10368, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 1296, 0, 0, 0, 0, 3888, 0, 0, 0, 0, 0, 0, 0, 0, 11664, 34992, 104976, 11664, 3888, 34992, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 1296, 0, 0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 1296, 1296, 1296, 1296, 1296, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 1296, 0, 0, 0, 0, 2592, 0, 0, 0, 0, 0, 0, 0, 0, 5184, 10368, 20736, 5184, 2592, 10368, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 1296, 0, 0, 0, 0, 5184, 0, 0, 0, 0, 0, 0, 0, 0, 20736, 82944, 331776, 20736, 5184, 82944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 1296, 0, 2592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1296, 1296, 2592, 0, 0, 2592, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 1296, 0, 5184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5184, 2592, 10368, 0, 0, 20736, 0, 0, 0, 0, 0, 0],
[0, 1296, 0, 0, 0, 0, 1296, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1296, 1296, 1296, 1296, 1296, 1296, 0, 0, 0, 0, 0, 0],
[0, 1296, 0, 0, 0, 0, 5184, 0, 20736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 82944, 20736, 82944, 20736, 5184, 331776, 0, 0, 0, 0, 0, 0],
[0, 1296, 0, 0, 0, 0, 2592, 0, 5184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10368, 5184, 10368, 5184, 2592, 20736, 0, 0, 0, 0, 0, 0],
[0, 1296, 0, 0, 0, 0, 3888, 0, 11664, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 34992, 11664, 34992, 11664, 3888, 104976, 0, 0, 0, 0, 0, 0],
[1296, 0, 0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1296, 1296, 1296, 1296, 1296, 1296],
[0, 0, 0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1296, 2592, 2592, 3888, 3888],
[1296, 0, 0, 0, 0, 2592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2592, 5184, 5184, 10368, 10368, 20736],
[0, 0, 0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2592, 5184, 10368, 15552, 31104],
[1296, 0, 0, 0, 0, 3888, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3888, 11664, 11664, 34992, 34992, 104976],
[1296, 0, 0, 0, 0, 5184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5184, 20736, 20736, 82944, 82944, 331776]]
def U : List Vec := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 3, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 3, 1, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, -1, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, -5, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -8, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 3, 3],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 4],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 3, 9],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 3],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]
def L0 : List (Sparse n) := [[(0, 1296)],
[(1, 1296)],
[(2, 1296)],
[(3, 1296)],
[(4, 1296)],
[(5, 1296)],
[(6, 1296)],
[(7, 1296)],
[(8, 1296)],
[(4, 1296), (9, 1296)],
[(4, 1296), (9, 2592), (10, 7776)],
[(4, 1296), (9, 3888), (10, 23328), (11, 31104)],
[(3, 1296), (12, 1296)],
[(3, 1296), (12, 2592), (13, 2592)],
[(3, 1296), (12, 3888), (13, 7776), (14, 7776)],
[(3, 1296), (12, 5184), (13, 15552), (14, 31104), (15, 31104)],
[(7, 1296), (16, 1296)],
[(7, 1296), (16, 2592), (17, 2592)],
[(2, 1296), (7, 3888), (16, 11664), (17, 23328), (18, 3888)],
[(2, 1296), (7, 1296), (16, 1296), (19, 1296)],
[(2, 1296), (7, 2592), (16, 5184), (17, 5184), (19, 5184), (20, 2592)],
[(2, 1296), (7, 5184), (16, 20736), (17, 62208), (18, 20736), (19, -41472), (20, -25920), (21, 10368)],
[(6, 1296), (8, 2592), (22, 1296)],
[(6, 1296), (8, 5184), (22, 5184), (23, 2592)],
[(1, 1296), (6, 1296), (8, 1296), (22, 1296), (24, 1296)],
[(1, 1296), (6, 5184), (8, 20736), (22, 82944), (23, 62208), (24, 82944), (25, 15552)],
[(1, 1296), (6, 2592), (8, 5184), (22, 10368), (23, 5184), (24, 10368), (25, 1296), (26, 1296)],
[(1, 1296), (6, 3888), (8, 11664), (22, 34992), (23, 23328), (24, 34992), (25, 5832), (26, 1944), (27, 7776)],
[(0, 1296), (5, 1296), (28, 1296)],
[(5, 1296), (29, 1296)],
[(0, 1296), (5, 2592), (28, 2592), (29, 2592), (30, 2592)],
[(5, 1296), (29, 2592), (31, 2592)],
[(0, 1296), (5, 3888), (28, 3888), (29, 7776), (30, 7776), (31, 3888), (32, 3888)],
[(0, 1296), (5, 5184), (28, 5184), (29, 15552), (30, 15552), (31, 15552), (32, 15552), (33, 31104)]]
def L (i : Fin n) : Sparse n := L0.getD i.val []
def d0 : Vec := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def d (i : Fin n) : ℤ := d0.getD i.val 0
def value : ℤ := -106812597861218438090308891221917397130628615839578078124377983515131378323419774711238566744864785656027203276074123264
private theorem row0 : times (d 0) (load A (0 : Fin n)) = timesRows U (L 0) := by decide +kernel
private theorem row1 : times (d 1) (load A (1 : Fin n)) = timesRows U (L 1) := by decide +kernel
private theorem row2 : times (d 2) (load A (2 : Fin n)) = timesRows U (L 2) := by decide +kernel
private theorem row3 : times (d 3) (load A (3 : Fin n)) = timesRows U (L 3) := by decide +kernel
private theorem row4 : times (d 4) (load A (4 : Fin n)) = timesRows U (L 4) := by decide +kernel
private theorem row5 : times (d 5) (load A (5 : Fin n)) = timesRows U (L 5) := by decide +kernel
private theorem row6 : times (d 6) (load A (6 : Fin n)) = timesRows U (L 6) := by decide +kernel
private theorem row7 : times (d 7) (load A (7 : Fin n)) = timesRows U (L 7) := by decide +kernel
private theorem row8 : times (d 8) (load A (8 : Fin n)) = timesRows U (L 8) := by decide +kernel
private theorem row9 : times (d 9) (load A (9 : Fin n)) = timesRows U (L 9) := by decide +kernel
private theorem row10 : times (d 10) (load A (10 : Fin n)) = timesRows U (L 10) := by decide +kernel
private theorem row11 : times (d 11) (load A (11 : Fin n)) = timesRows U (L 11) := by decide +kernel
private theorem row12 : times (d 12) (load A (12 : Fin n)) = timesRows U (L 12) := by decide +kernel
private theorem row13 : times (d 13) (load A (13 : Fin n)) = timesRows U (L 13) := by decide +kernel
private theorem row14 : times (d 14) (load A (14 : Fin n)) = timesRows U (L 14) := by decide +kernel
private theorem row15 : times (d 15) (load A (15 : Fin n)) = timesRows U (L 15) := by decide +kernel
private theorem row16 : times (d 16) (load A (16 : Fin n)) = timesRows U (L 16) := by decide +kernel
private theorem row17 : times (d 17) (load A (17 : Fin n)) = timesRows U (L 17) := by decide +kernel
private theorem row18 : times (d 18) (load A (18 : Fin n)) = timesRows U (L 18) := by decide +kernel
private theorem row19 : times (d 19) (load A (19 : Fin n)) = timesRows U (L 19) := by decide +kernel
private theorem row20 : times (d 20) (load A (20 : Fin n)) = timesRows U (L 20) := by decide +kernel
private theorem row21 : times (d 21) (load A (21 : Fin n)) = timesRows U (L 21) := by decide +kernel
private theorem row22 : times (d 22) (load A (22 : Fin n)) = timesRows U (L 22) := by decide +kernel
private theorem row23 : times (d 23) (load A (23 : Fin n)) = timesRows U (L 23) := by decide +kernel
private theorem row24 : times (d 24) (load A (24 : Fin n)) = timesRows U (L 24) := by decide +kernel
private theorem row25 : times (d 25) (load A (25 : Fin n)) = timesRows U (L 25) := by decide +kernel
private theorem row26 : times (d 26) (load A (26 : Fin n)) = timesRows U (L 26) := by decide +kernel
private theorem row27 : times (d 27) (load A (27 : Fin n)) = timesRows U (L 27) := by decide +kernel
private theorem row28 : times (d 28) (load A (28 : Fin n)) = timesRows U (L 28) := by decide +kernel
private theorem row29 : times (d 29) (load A (29 : Fin n)) = timesRows U (L 29) := by decide +kernel
private theorem row30 : times (d 30) (load A (30 : Fin n)) = timesRows U (L 30) := by decide +kernel
private theorem row31 : times (d 31) (load A (31 : Fin n)) = timesRows U (L 31) := by decide +kernel
private theorem row32 : times (d 32) (load A (32 : Fin n)) = timesRows U (L 32) := by decide +kernel
private theorem row33 : times (d 33) (load A (33 : Fin n)) = timesRows U (L 33) := by decide +kernel
private theorem rows (i : Fin n) : times (d i) (load A i) = timesRows U (L i) := by
  fin_cases i
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25
  · exact row26
  · exact row27
  · exact row28
  · exact row29
  · exact row30
  · exact row31
  · exact row32
  · exact row33
theorem determinant : (mat A : Matrix (Fin n) (Fin n) ℤ).det = value := by
  apply scaled_lu A U L d value _ _ rows
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms determinant
end PaperI.IntegerRows.ResidualM5


namespace PaperI.IntegerRows.ResidualM5
open PaperII.FChart
open PaperII.DChart (atZeroInt)
def rpA (i : Fin 34) : Fin 34 := ([0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 21, 29, 12, 20, 28, 33, 16, 24, 27, 11, 19, 32, 15, 23, 10, 31, 18, 26, 9, 14, 17, 22, 25, 30] : List (Fin 34)).getD i.val 0
def rpB (i : Fin 34) : Fin 34 := ([0, 1, 2, 3, 4, 5, 6, 7, 8, 28, 24, 19, 12, 9, 29, 22, 16, 30, 26, 20, 13, 10, 31, 23, 17, 32, 27, 18, 14, 11, 33, 25, 21, 15] : List (Fin 34)).getD i.val 0
def rp : Equiv.Perm (Fin 34) :=
  ⟨rpA, rpB, by unfold Function.LeftInverse; decide +kernel,
    by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩
def cpA (i : Fin 34) : Fin 34 := ([1, 5, 12, 23, 0, 4, 11, 22, 21, 3, 9, 19, 27, 30, 32, 33, 26, 29, 31, 17, 15, 18, 16, 14, 25, 8, 7, 28, 2, 6, 10, 13, 20, 24] : List (Fin 34)).getD i.val 0
def cpB (i : Fin 34) : Fin 34 := ([4, 0, 28, 9, 5, 1, 29, 26, 25, 10, 30, 6, 2, 31, 23, 20, 22, 19, 21, 11, 32, 8, 7, 3, 33, 24, 16, 12, 27, 17, 13, 18, 14, 15] : List (Fin 34)).getD i.val 0
def cp : Equiv.Perm (Fin 34) :=
  ⟨cpA, cpB, by unfold Function.LeftInverse; decide +kernel,
    by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩
private theorem literal_0 : ∀ j : Fin 34, treeMatrix .M5 (rp 0) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 0 j) := by decide +kernel
private theorem literal_1 : ∀ j : Fin 34, treeMatrix .M5 (rp 1) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 1 j) := by decide +kernel
private theorem literal_2 : ∀ j : Fin 34, treeMatrix .M5 (rp 2) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 2 j) := by decide +kernel
private theorem literal_3 : ∀ j : Fin 34, treeMatrix .M5 (rp 3) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 3 j) := by decide +kernel
private theorem literal_4 : ∀ j : Fin 34, treeMatrix .M5 (rp 4) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 4 j) := by decide +kernel
private theorem literal_5 : ∀ j : Fin 34, treeMatrix .M5 (rp 5) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 5 j) := by decide +kernel
private theorem literal_6 : ∀ j : Fin 34, treeMatrix .M5 (rp 6) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 6 j) := by decide +kernel
private theorem literal_7 : ∀ j : Fin 34, treeMatrix .M5 (rp 7) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 7 j) := by decide +kernel
private theorem literal_8 : ∀ j : Fin 34, treeMatrix .M5 (rp 8) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 8 j) := by decide +kernel
private theorem literal_9 : ∀ j : Fin 34, treeMatrix .M5 (rp 9) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 9 j) := by decide +kernel
private theorem literal_10 : ∀ j : Fin 34, treeMatrix .M5 (rp 10) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 10 j) := by decide +kernel
private theorem literal_11 : ∀ j : Fin 34, treeMatrix .M5 (rp 11) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 11 j) := by decide +kernel
private theorem literal_12 : ∀ j : Fin 34, treeMatrix .M5 (rp 12) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 12 j) := by decide +kernel
private theorem literal_13 : ∀ j : Fin 34, treeMatrix .M5 (rp 13) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 13 j) := by decide +kernel
private theorem literal_14 : ∀ j : Fin 34, treeMatrix .M5 (rp 14) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 14 j) := by decide +kernel
private theorem literal_15 : ∀ j : Fin 34, treeMatrix .M5 (rp 15) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 15 j) := by decide +kernel
private theorem literal_16 : ∀ j : Fin 34, treeMatrix .M5 (rp 16) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 16 j) := by decide +kernel
private theorem literal_17 : ∀ j : Fin 34, treeMatrix .M5 (rp 17) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 17 j) := by decide +kernel
private theorem literal_18 : ∀ j : Fin 34, treeMatrix .M5 (rp 18) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 18 j) := by decide +kernel
private theorem literal_19 : ∀ j : Fin 34, treeMatrix .M5 (rp 19) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 19 j) := by decide +kernel
private theorem literal_20 : ∀ j : Fin 34, treeMatrix .M5 (rp 20) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 20 j) := by decide +kernel
private theorem literal_21 : ∀ j : Fin 34, treeMatrix .M5 (rp 21) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 21 j) := by decide +kernel
private theorem literal_22 : ∀ j : Fin 34, treeMatrix .M5 (rp 22) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 22 j) := by decide +kernel
private theorem literal_23 : ∀ j : Fin 34, treeMatrix .M5 (rp 23) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 23 j) := by decide +kernel
private theorem literal_24 : ∀ j : Fin 34, treeMatrix .M5 (rp 24) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 24 j) := by decide +kernel
private theorem literal_25 : ∀ j : Fin 34, treeMatrix .M5 (rp 25) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 25 j) := by decide +kernel
private theorem literal_26 : ∀ j : Fin 34, treeMatrix .M5 (rp 26) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 26 j) := by decide +kernel
private theorem literal_27 : ∀ j : Fin 34, treeMatrix .M5 (rp 27) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 27 j) := by decide +kernel
private theorem literal_28 : ∀ j : Fin 34, treeMatrix .M5 (rp 28) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 28 j) := by decide +kernel
private theorem literal_29 : ∀ j : Fin 34, treeMatrix .M5 (rp 29) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 29 j) := by decide +kernel
private theorem literal_30 : ∀ j : Fin 34, treeMatrix .M5 (rp 30) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 30 j) := by decide +kernel
private theorem literal_31 : ∀ j : Fin 34, treeMatrix .M5 (rp 31) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 31 j) := by decide +kernel
private theorem literal_32 : ∀ j : Fin 34, treeMatrix .M5 (rp 32) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 32 j) := by decide +kernel
private theorem literal_33 : ∀ j : Fin 34, treeMatrix .M5 (rp 33) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 33 j) := by decide +kernel
theorem actual_abs_det :
    |(minorMatrix .M5 (modelStates .M5)).det| = expected .M5 := by
  have hdet : (mat A : Matrix (Fin 34) (Fin 34) ℤ).det = value := by
    exact @Eq.ndrec ℕ n (fun k => (mat A : Matrix (Fin k) (Fin k) ℤ).det = value) determinant 34 rfl
  refine link_integer .M5 A value rp cp ?_ hdet (by decide +kernel)
  intro i
  fin_cases i
  · exact literal_0
  · exact literal_1
  · exact literal_2
  · exact literal_3
  · exact literal_4
  · exact literal_5
  · exact literal_6
  · exact literal_7
  · exact literal_8
  · exact literal_9
  · exact literal_10
  · exact literal_11
  · exact literal_12
  · exact literal_13
  · exact literal_14
  · exact literal_15
  · exact literal_16
  · exact literal_17
  · exact literal_18
  · exact literal_19
  · exact literal_20
  · exact literal_21
  · exact literal_22
  · exact literal_23
  · exact literal_24
  · exact literal_25
  · exact literal_26
  · exact literal_27
  · exact literal_28
  · exact literal_29
  · exact literal_30
  · exact literal_31
  · exact literal_32
  · exact literal_33
#print axioms actual_abs_det
end PaperI.IntegerRows.ResidualM5


namespace PaperI.IntegerRows.ResidualP4
abbrev n : ℕ := 34
def A : List Vec := [[1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 648, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2592, 2592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 1296, 0, 0, 0, 0, 1296, 0, 0, 1296, 0, 0, 0, 0, 0, 324, 648, 648, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 1296, 0, 0, 0, 0, 2592, 0, 0, 5184, 0, 0, 0, 0, 0, 5184, 5184, 2592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 1296, 0, 0, 0, 0, 3888, 0, 0, 11664, 0, 0, 0, 0, 0, 26244, 17496, 5832, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[1296, 0, 0, 0, 0, 1296, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 648, 648, 1296, 324, 648, 324, 162, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 1296, 0, 0, 2592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1296, 1944, 3888, 1296, 2592, 1620, 972, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1296, 3888, 1296, 3240, 2592, 1944, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[1296, 0, 0, 0, 0, 2592, 0, 0, 5184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2592, 5184, 10368, 5184, 10368, 10368, 10368, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2592, 7776, 5184, 12960, 20736, 31104, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 1296, 0, 0, 5184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2592, 7776, 15552, 10368, 20736, 25920, 31104, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[1296, 0, 0, 0, 0, 3888, 0, 0, 11664, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5832, 17496, 34992, 26244, 52488, 78732, 118098, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 1296, 0, 0, 2592, 0, 0, 1296, 3888, 5184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 648, 1134, 1944, 3240, 972, 1620, 1296, 2592, 1944],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 648, 972, 1296, 1296, 972, 1296, 1296, 1296, 1296],
[0, 0, 0, 0, 0, 0, 0, 1296, 0, 0, 0, 3888, 7776, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1944, 2916, 4212, 5832, 1944, 2592, 1296, 3240, 1296],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 41472, 31104, 20736, 10368, 15552, 10368, 5184, 5184, 2592],
[0, 0, 0, 0, 1296, 0, 0, 5184, 0, 0, 2592, 15552, 41472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 82944, 72576, 62208, 51840, 31104, 25920, 10368, 20736, 7776],
[0, 0, 0, 0, 0, 0, 0, 1296, 0, 0, 0, 7776, 31104, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 124416, 93312, 67392, 46656, 31104, 20736, 5184, 12960, 2592],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 472392, 236196, 104976, 34992, 78732, 34992, 11664, 11664, 3888],
[0, 0, 0, 0, 1296, 0, 0, 7776, 0, 0, 3888, 34992, 139968, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1417176, 826686, 472392, 262440, 236196, 131220, 34992, 69984, 17496],
[0, 0, 0, 0, 0, 0, 0, 1296, 0, 0, 0, 11664, 69984, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1417176, 708588, 341172, 157464, 157464, 69984, 11664, 29160, 3888]]
def U : List Vec := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 8, 2, 4, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 4, 2, 4, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 4, 8, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 4, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 7, 12, 20, 6, 10, 8, 16, 12],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -4, -12, 0, -2, 0, -8, -4],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 6, -3, -4, -8, -2, -8],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -28, 54, 92, 162, 114, 209],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3, 5, 19, 17, 37],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -70, -192, -174, -347],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 96, 150, 401],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 42, 79],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1]]
def L0 : List (Sparse n) := [[(0, 1296)],
[(1, 1296)],
[(2, 1296)],
[(3, 1296)],
[(4, 1296)],
[(5, 1296)],
[(6, 1296)],
[(7, 1296)],
[(8, 1296)],
[(9, 1296)],
[(10, 1296)],
[(11, 1296)],
[(12, 1296)],
[(2, 1296), (13, 648)],
[(2, 1296), (13, 2592), (14, 2592)],
[(1, 1296), (6, 1296), (9, 1296), (15, 324)],
[(1, 1296), (6, 2592), (9, 5184), (15, 5184), (16, 2592)],
[(1, 1296), (6, 3888), (9, 11664), (15, 26244), (16, 17496), (17, 5832)],
[(0, 1296), (5, 1296), (8, 1296), (18, 162)],
[(5, 1296), (8, 2592), (18, 324), (19, 324)],
[(8, 1296), (19, 648), (20, 648)],
[(0, 1296), (5, 2592), (8, 5184), (18, 648), (19, 1296), (21, 648)],
[(8, 1296), (19, 1296), (20, 1296), (21, 1296), (22, 1296)],
[(5, 1296), (8, 5184), (18, 648), (19, 2592), (21, 1944), (23, 1296)],
[(0, 1296), (5, 3888), (8, 11664), (18, 1458), (19, 5832), (21, 5832), (23, 11664), (24, 5832)],
[(4, 1296), (7, 2592), (10, 1296), (11, 3888), (12, 5184), (25, 162)],
[(10, 1296), (25, 162), (26, 162)],
[(7, 1296), (11, 3888), (12, 7776), (25, 486), (26, 486), (27, 324)],
[(10, 1296), (25, 10368), (26, 41472), (27, 62208), (28, 2592)],
[(4, 9072), (7, 36288), (10, 18144), (11, 108864), (12, 290304), (25, 145152), (26, 508032), (27, 725760), (28, 28512), (29, 5184)],
[(7, 9072), (11, 54432), (12, 217728), (25, 217728), (26, 870912), (27, 1342656), (28, 58320), (29, 69984), (30, 9072)],
[(10, 9072), (25, 826686), (26, 4133430), (27, 7348320), (28, 384912), (29, 1049760), (30, 157464), (31, 1944)],
[(4, 18144), (7, 108864), (10, 54432), (11, 489888), (12, 1959552), (25, 4960116), (26, 23147208), (27, 39680928), (28, 1994544), (29, 5038848), (30, 734832), (31, 5103), (32, 5103)],
[(7, 9072), (11, 81648), (12, 489888), (25, 2480058), (26, 12400290), (27, 22228668), (28, 1180980), (29, 3621672), (30, 533628), (31, 4131), (32, 5103), (33, 20412)]]
def L (i : Fin n) : Sparse n := L0.getD i.val []
def d0 : Vec := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 7, 7, 7, 14, 7]
def d (i : Fin n) : ℤ := d0.getD i.val 0
def value : ℤ := -1958453115441592410116415746446232084193500573133764241890694527378444569876721887502362283682008709388818186240
private theorem row0 : times (d 0) (load A (0 : Fin n)) = timesRows U (L 0) := by decide +kernel
private theorem row1 : times (d 1) (load A (1 : Fin n)) = timesRows U (L 1) := by decide +kernel
private theorem row2 : times (d 2) (load A (2 : Fin n)) = timesRows U (L 2) := by decide +kernel
private theorem row3 : times (d 3) (load A (3 : Fin n)) = timesRows U (L 3) := by decide +kernel
private theorem row4 : times (d 4) (load A (4 : Fin n)) = timesRows U (L 4) := by decide +kernel
private theorem row5 : times (d 5) (load A (5 : Fin n)) = timesRows U (L 5) := by decide +kernel
private theorem row6 : times (d 6) (load A (6 : Fin n)) = timesRows U (L 6) := by decide +kernel
private theorem row7 : times (d 7) (load A (7 : Fin n)) = timesRows U (L 7) := by decide +kernel
private theorem row8 : times (d 8) (load A (8 : Fin n)) = timesRows U (L 8) := by decide +kernel
private theorem row9 : times (d 9) (load A (9 : Fin n)) = timesRows U (L 9) := by decide +kernel
private theorem row10 : times (d 10) (load A (10 : Fin n)) = timesRows U (L 10) := by decide +kernel
private theorem row11 : times (d 11) (load A (11 : Fin n)) = timesRows U (L 11) := by decide +kernel
private theorem row12 : times (d 12) (load A (12 : Fin n)) = timesRows U (L 12) := by decide +kernel
private theorem row13 : times (d 13) (load A (13 : Fin n)) = timesRows U (L 13) := by decide +kernel
private theorem row14 : times (d 14) (load A (14 : Fin n)) = timesRows U (L 14) := by decide +kernel
private theorem row15 : times (d 15) (load A (15 : Fin n)) = timesRows U (L 15) := by decide +kernel
private theorem row16 : times (d 16) (load A (16 : Fin n)) = timesRows U (L 16) := by decide +kernel
private theorem row17 : times (d 17) (load A (17 : Fin n)) = timesRows U (L 17) := by decide +kernel
private theorem row18 : times (d 18) (load A (18 : Fin n)) = timesRows U (L 18) := by decide +kernel
private theorem row19 : times (d 19) (load A (19 : Fin n)) = timesRows U (L 19) := by decide +kernel
private theorem row20 : times (d 20) (load A (20 : Fin n)) = timesRows U (L 20) := by decide +kernel
private theorem row21 : times (d 21) (load A (21 : Fin n)) = timesRows U (L 21) := by decide +kernel
private theorem row22 : times (d 22) (load A (22 : Fin n)) = timesRows U (L 22) := by decide +kernel
private theorem row23 : times (d 23) (load A (23 : Fin n)) = timesRows U (L 23) := by decide +kernel
private theorem row24 : times (d 24) (load A (24 : Fin n)) = timesRows U (L 24) := by decide +kernel
private theorem row25 : times (d 25) (load A (25 : Fin n)) = timesRows U (L 25) := by decide +kernel
private theorem row26 : times (d 26) (load A (26 : Fin n)) = timesRows U (L 26) := by decide +kernel
private theorem row27 : times (d 27) (load A (27 : Fin n)) = timesRows U (L 27) := by decide +kernel
private theorem row28 : times (d 28) (load A (28 : Fin n)) = timesRows U (L 28) := by decide +kernel
private theorem row29 : times (d 29) (load A (29 : Fin n)) = timesRows U (L 29) := by decide +kernel
private theorem row30 : times (d 30) (load A (30 : Fin n)) = timesRows U (L 30) := by decide +kernel
private theorem row31 : times (d 31) (load A (31 : Fin n)) = timesRows U (L 31) := by decide +kernel
private theorem row32 : times (d 32) (load A (32 : Fin n)) = timesRows U (L 32) := by decide +kernel
private theorem row33 : times (d 33) (load A (33 : Fin n)) = timesRows U (L 33) := by decide +kernel
private theorem rows (i : Fin n) : times (d i) (load A i) = timesRows U (L i) := by
  fin_cases i
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25
  · exact row26
  · exact row27
  · exact row28
  · exact row29
  · exact row30
  · exact row31
  · exact row32
  · exact row33
theorem determinant : (mat A : Matrix (Fin n) (Fin n) ℤ).det = value := by
  apply scaled_lu A U L d value _ _ rows
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms determinant
end PaperI.IntegerRows.ResidualP4


namespace PaperI.IntegerRows.ResidualP4
open PaperII.FChart
open PaperII.DChart (atZeroInt)
def rpA (i : Fin 34) : Fin 34 := ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 23, 14, 22, 30, 13, 17, 19, 21, 27, 25, 29, 16, 20, 18, 28, 24, 26, 33, 31, 32] : List (Fin 34)).getD i.val 0
def rpB (i : Fin 34) : Fin 34 := ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 18, 15, 13, 25, 19, 27, 20, 26, 21, 16, 14, 29, 23, 30, 22, 28, 24, 17, 32, 33, 31] : List (Fin 34)).getD i.val 0
def rp : Equiv.Perm (Fin 34) :=
  ⟨rpA, rpB, by unfold Function.LeftInverse; decide +kernel,
    by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩
def cpA (i : Fin 34) : Fin 34 := ([1, 5, 12, 23, 0, 4, 11, 3, 10, 21, 2, 9, 19, 27, 22, 30, 26, 15, 7, 14, 20, 17, 25, 29, 32, 33, 31, 28, 24, 18, 16, 8, 13, 6] : List (Fin 34)).getD i.val 0
def cpB (i : Fin 34) : Fin 34 := ([4, 0, 10, 7, 5, 1, 33, 18, 31, 11, 8, 6, 2, 32, 19, 17, 30, 21, 29, 12, 20, 9, 14, 3, 28, 22, 16, 13, 27, 23, 15, 26, 24, 25] : List (Fin 34)).getD i.val 0
def cp : Equiv.Perm (Fin 34) :=
  ⟨cpA, cpB, by unfold Function.LeftInverse; decide +kernel,
    by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩
private theorem literal_0 : ∀ j : Fin 34, treeMatrix .P4 (rp 0) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 0 j) := by decide +kernel
private theorem literal_1 : ∀ j : Fin 34, treeMatrix .P4 (rp 1) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 1 j) := by decide +kernel
private theorem literal_2 : ∀ j : Fin 34, treeMatrix .P4 (rp 2) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 2 j) := by decide +kernel
private theorem literal_3 : ∀ j : Fin 34, treeMatrix .P4 (rp 3) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 3 j) := by decide +kernel
private theorem literal_4 : ∀ j : Fin 34, treeMatrix .P4 (rp 4) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 4 j) := by decide +kernel
private theorem literal_5 : ∀ j : Fin 34, treeMatrix .P4 (rp 5) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 5 j) := by decide +kernel
private theorem literal_6 : ∀ j : Fin 34, treeMatrix .P4 (rp 6) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 6 j) := by decide +kernel
private theorem literal_7 : ∀ j : Fin 34, treeMatrix .P4 (rp 7) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 7 j) := by decide +kernel
private theorem literal_8 : ∀ j : Fin 34, treeMatrix .P4 (rp 8) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 8 j) := by decide +kernel
private theorem literal_9 : ∀ j : Fin 34, treeMatrix .P4 (rp 9) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 9 j) := by decide +kernel
private theorem literal_10 : ∀ j : Fin 34, treeMatrix .P4 (rp 10) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 10 j) := by decide +kernel
private theorem literal_11 : ∀ j : Fin 34, treeMatrix .P4 (rp 11) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 11 j) := by decide +kernel
private theorem literal_12 : ∀ j : Fin 34, treeMatrix .P4 (rp 12) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 12 j) := by decide +kernel
private theorem literal_13 : ∀ j : Fin 34, treeMatrix .P4 (rp 13) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 13 j) := by decide +kernel
private theorem literal_14 : ∀ j : Fin 34, treeMatrix .P4 (rp 14) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 14 j) := by decide +kernel
private theorem literal_15 : ∀ j : Fin 34, treeMatrix .P4 (rp 15) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 15 j) := by decide +kernel
private theorem literal_16 : ∀ j : Fin 34, treeMatrix .P4 (rp 16) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 16 j) := by decide +kernel
private theorem literal_17 : ∀ j : Fin 34, treeMatrix .P4 (rp 17) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 17 j) := by decide +kernel
private theorem literal_18 : ∀ j : Fin 34, treeMatrix .P4 (rp 18) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 18 j) := by decide +kernel
private theorem literal_19 : ∀ j : Fin 34, treeMatrix .P4 (rp 19) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 19 j) := by decide +kernel
private theorem literal_20 : ∀ j : Fin 34, treeMatrix .P4 (rp 20) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 20 j) := by decide +kernel
private theorem literal_21 : ∀ j : Fin 34, treeMatrix .P4 (rp 21) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 21 j) := by decide +kernel
private theorem literal_22 : ∀ j : Fin 34, treeMatrix .P4 (rp 22) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 22 j) := by decide +kernel
private theorem literal_23 : ∀ j : Fin 34, treeMatrix .P4 (rp 23) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 23 j) := by decide +kernel
private theorem literal_24 : ∀ j : Fin 34, treeMatrix .P4 (rp 24) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 24 j) := by decide +kernel
private theorem literal_25 : ∀ j : Fin 34, treeMatrix .P4 (rp 25) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 25 j) := by decide +kernel
private theorem literal_26 : ∀ j : Fin 34, treeMatrix .P4 (rp 26) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 26 j) := by decide +kernel
private theorem literal_27 : ∀ j : Fin 34, treeMatrix .P4 (rp 27) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 27 j) := by decide +kernel
private theorem literal_28 : ∀ j : Fin 34, treeMatrix .P4 (rp 28) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 28 j) := by decide +kernel
private theorem literal_29 : ∀ j : Fin 34, treeMatrix .P4 (rp 29) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 29 j) := by decide +kernel
private theorem literal_30 : ∀ j : Fin 34, treeMatrix .P4 (rp 30) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 30 j) := by decide +kernel
private theorem literal_31 : ∀ j : Fin 34, treeMatrix .P4 (rp 31) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 31 j) := by decide +kernel
private theorem literal_32 : ∀ j : Fin 34, treeMatrix .P4 (rp 32) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 32 j) := by decide +kernel
private theorem literal_33 : ∀ j : Fin 34, treeMatrix .P4 (rp 33) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 33 j) := by decide +kernel
theorem actual_abs_det :
    |(minorMatrix .P4 (modelStates .P4)).det| = expected .P4 := by
  have hdet : (mat A : Matrix (Fin 34) (Fin 34) ℤ).det = value := by
    exact @Eq.ndrec ℕ n (fun k => (mat A : Matrix (Fin k) (Fin k) ℤ).det = value) determinant 34 rfl
  refine link_integer .P4 A value rp cp ?_ hdet (by decide +kernel)
  intro i
  fin_cases i
  · exact literal_0
  · exact literal_1
  · exact literal_2
  · exact literal_3
  · exact literal_4
  · exact literal_5
  · exact literal_6
  · exact literal_7
  · exact literal_8
  · exact literal_9
  · exact literal_10
  · exact literal_11
  · exact literal_12
  · exact literal_13
  · exact literal_14
  · exact literal_15
  · exact literal_16
  · exact literal_17
  · exact literal_18
  · exact literal_19
  · exact literal_20
  · exact literal_21
  · exact literal_22
  · exact literal_23
  · exact literal_24
  · exact literal_25
  · exact literal_26
  · exact literal_27
  · exact literal_28
  · exact literal_29
  · exact literal_30
  · exact literal_31
  · exact literal_32
  · exact literal_33
#print axioms actual_abs_det
end PaperI.IntegerRows.ResidualP4


namespace PaperI.IntegerRows.ResidualC5
abbrev n : ℕ := 34
def A : List Vec := [[1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 1296, 0, 1296, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1296],
[0, 0, 0, 0, 0, 0, 1296, 0, 2592, 5184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10368],
[1296, 1296, 1296, 972, 648, 1944, 648, 540, 243, 90, 2592, 3888, 5184, 1134, 2592, 864, 3240, 1620, 1080, 1296, 216, 12, 432, 54, 252, 756, 648, 1944, 378, 144, 288, 162, 60, 33],
[2592, 10368, 1296, 31104, 2592, 7776, 82944, 8640, 62208, 46080, 5184, 15552, 41472, 72576, 20736, 6912, 51840, 25920, 17280, 41472, 6912, 24576, 55296, 13824, 16128, 48384, 20736, 62208, 24192, 18432, 36864, 41472, 30720, 33792],
[3888, 34992, 1296, 236196, 5832, 17496, 1417176, 43740, 1594323, 1771470, 7776, 34992, 139968, 826686, 69984, 23328, 262440, 131220, 87480, 314928, 52488, 2125764, 944784, 354294, 183708, 551124, 157464, 472392, 275562, 314928, 629856, 1062882, 1180980, 1948617],
[0, 0, 0, 1296, 0, 0, 23328, 0, 58320, 139968, 0, 0, 0, 3888, 0, 0, 0, 0, 0, 0, 0, 629856, 11664, 34992, 0, 0, 0, 0, 3888, 11664, 0, 34992, 104976, 314928],
[1296, 1296, 0, 972, 1296, 1296, 648, 864, 324, 144, 0, 0, 0, 972, 1296, 1296, 1296, 1296, 1296, 1296, 432, 24, 540, 108, 432, 864, 864, 1296, 540, 252, 432, 252, 108, 60],
[0, 0, 0, 0, 1296, 0, 0, 648, 162, 108, 0, 0, 0, 0, 0, 1296, 0, 0, 1296, 1296, 432, 24, 324, 108, 432, 648, 648, 0, 324, 216, 432, 216, 108, 54],
[0, 2592, 0, 3888, 0, 1296, 3888, 1944, 2106, 1044, 0, 0, 0, 4860, 2592, 1296, 3888, 3888, 2592, 3888, 1296, 216, 2916, 648, 1728, 3672, 2808, 5184, 2376, 1296, 2160, 1548, 756, 486],
[0, 1296, 0, 1944, 0, 0, 1944, 1296, 1296, 792, 0, 0, 0, 1944, 0, 0, 0, 1296, 0, 0, 1296, 216, 1512, 648, 1296, 1296, 1296, 1296, 1512, 1080, 1296, 1080, 648, 432],
[0, 0, 0, 0, 1296, 0, 0, 2592, 10368, 13824, 0, 0, 0, 0, 0, 2592, 0, 0, 5184, 10368, 3456, 12288, 10368, 6912, 6912, 10368, 5184, 0, 5184, 6912, 13824, 13824, 13824, 13824],
[0, 0, 0, 0, 1296, 0, 0, 5832, 118098, 236196, 0, 0, 0, 0, 0, 3888, 0, 0, 11664, 34992, 11664, 472392, 78732, 78732, 34992, 52488, 17496, 0, 26244, 52488, 104976, 157464, 236196, 354294],
[0, 0, 0, 0, 0, 0, 0, 1296, 972, 1080, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2592, 432, 1296, 1296, 2592, 1296, 1296, 0, 1296, 1728, 2592, 1728, 1296, 756],
[0, 0, 0, 1296, 0, 0, 2592, 0, 2160, 1728, 0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 864, 1296, 1296, 0, 0, 0, 0, 1296, 1296, 0, 1296, 1296, 1296],
[0, 0, 0, 1296, 0, 0, 10368, 0, 17280, 27648, 0, 0, 0, 2592, 0, 0, 0, 0, 0, 0, 0, 55296, 5184, 10368, 0, 0, 0, 0, 2592, 5184, 0, 10368, 20736, 41472],
[0, 0, 0, 1296, 0, 0, 41472, 0, 138240, 442368, 0, 0, 0, 5184, 0, 0, 0, 0, 0, 0, 0, 3538944, 20736, 82944, 0, 0, 0, 0, 5184, 20736, 0, 82944, 331776, 1327104],
[0, 0, 0, 0, 0, 0, 0, 1296, 15552, 34560, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5184, 55296, 10368, 20736, 10368, 5184, 2592, 0, 5184, 13824, 20736, 27648, 41472, 48384],
[0, 0, 0, 0, 1296, 0, 0, 10368, 663552, 1769472, 0, 0, 0, 0, 0, 5184, 0, 0, 20736, 82944, 27648, 6291456, 331776, 442368, 110592, 165888, 41472, 0, 82944, 221184, 442368, 884736, 1769472, 3538944],
[0, 1296, 0, 17496, 0, 0, 157464, 3888, 314928, 577368, 0, 0, 0, 52488, 0, 0, 0, 3888, 0, 0, 11664, 1417176, 122472, 157464, 34992, 34992, 11664, 11664, 40824, 87480, 104976, 262440, 472392, 944784],
[1296, 5184, 0, 15552, 2592, 2592, 41472, 6912, 41472, 36864, 0, 0, 0, 31104, 5184, 5184, 10368, 10368, 10368, 20736, 6912, 24576, 34560, 13824, 13824, 27648, 13824, 20736, 17280, 16128, 27648, 32256, 27648, 30720],
[0, 5184, 0, 31104, 0, 1296, 124416, 7776, 134784, 133632, 0, 0, 0, 77760, 5184, 2592, 15552, 15552, 10368, 31104, 10368, 110592, 93312, 41472, 27648, 58752, 22464, 41472, 38016, 41472, 69120, 99072, 96768, 124416],
[0, 1296, 0, 7776, 0, 0, 31104, 2592, 41472, 50688, 0, 0, 0, 15552, 0, 0, 0, 2592, 0, 0, 5184, 55296, 24192, 20736, 10368, 10368, 5184, 5184, 12096, 17280, 20736, 34560, 41472, 55296],
[0, 1296, 0, 31104, 0, 0, 497664, 5184, 1327104, 3244032, 0, 0, 0, 124416, 0, 0, 0, 5184, 0, 0, 20736, 14155776, 387072, 663552, 82944, 82944, 20736, 20736, 96768, 276480, 331776, 1105920, 2654208, 7077888],
[1296, 11664, 0, 78732, 3888, 3888, 472392, 23328, 708588, 944784, 0, 0, 0, 236196, 11664, 11664, 34992, 34992, 34992, 104976, 34992, 1417176, 393660, 236196, 104976, 209952, 69984, 104976, 131220, 183708, 314928, 551124, 708588, 1180980],
[1296, 20736, 0, 248832, 5184, 5184, 2654208, 55296, 5308416, 9437184, 0, 0, 0, 995328, 20736, 20736, 82944, 82944, 82944, 331776, 110592, 25165824, 2211840, 1769472, 442368, 884736, 221184, 331776, 552960, 1032192, 1769472, 4128768, 7077888, 15728640],
[5184, 82944, 1296, 995328, 10368, 31104, 10616832, 138240, 15925248, 23592960, 10368, 62208, 331776, 4644864, 165888, 55296, 829440, 414720, 276480, 1327104, 221184, 50331648, 7077888, 3538944, 1032192, 3096576, 663552, 1990656, 1548288, 2359296, 4718592, 10616832, 15728640, 34603008]]
def U : List Vec := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 864, 1296, 1728, 378, 864, 288, 1080, 540, 360, 432, 72, 280, 144, 18, 84, 252, 216, 648, 126, 48, 96, 54, 20, 83],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1296, 5184, 11718, 2592, 864, 7560, 3780, 2520, 6480, 1080, 12264, 9072, 2286, 2604, 7812, 3240, 9720, 3906, 3024, 6048, 6858, 5100, 3245],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 864, 17010, 432, 144, 3240, 1620, 1080, 5400, 900, -25885, 21672, 8694, 3780, 11340, 2700, 8100, 5670, 7224, 14448, 26082, 30250, -6564],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 9, 0, 0, 0, 0, 1, 3, 0, 9, 27, 3],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 54, 54, 54, 54, 54, 54, 18, 40, -99, -360, 18, 36, 36, 54, -18, -111, 18, -354, -1089, -110],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 216, 0, 0, 216, 216, 72, 40, 54, 18, 72, 108, 108, 0, 54, 36, 72, 36, 18, 9],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 108, 108, 108, 216, 72, 322, -549, -2142, 108, 216, 144, 216, -108, -645, 144, -2082, -6507, -640],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 9, 17, -30, -117, 9, 9, 9, 9, -3, -33, 9, -114, -360, -36],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 72, 216, 72, -632, 270, 186, 168, 252, 108, 0, 126, 180, 360, 372, 378, -195],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 108, 36, -5623, 675, 810, 216, 324, 54, 0, 162, 450, 900, 1620, 2709, -1350],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, -12, 12, 12, 24, 12, 12, 0, 12, 16, 24, 16, 12, -5],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -3, -12, 0, 0, 0, 0, 0, -3, 0, -12, -39, -4],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -63, -255, 0, 0, 0, 0, 0, -63, 0, -255, -837, -97],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -51, 0, 0, 0, 0, 0, 0, 0, -51, -285, -95],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 408, 204, 0, 0, 204, 204, 1224, 476, 1002, 453],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 408, 0, 0, 102, -1224, 2856, 6154, 26623, 7588],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 102, 204, -782, 0, -2244, -4182, -15381, -3631],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 816, -1496, -34, 1224, 3672, 6191, -3790],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -170, 0, -680, -1462, -4897, -686],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1020, -3400, -8024, -28684, -4297],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -340, 2176, 12696, 6833],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -30804, -159029, -75852],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2542, -4389],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1]]
def L0 : List (Sparse n) := [[(0, 1296)],
[(1, 1296)],
[(2, 1296)],
[(3, 1296)],
[(4, 1296)],
[(5, 1296)],
[(6, 1296)],
[(7, 1296)],
[(6, 1296), (8, 1296)],
[(6, 1296), (8, 2592), (9, 2592)],
[(0, 1296), (1, 1296), (2, 1296), (3, 972), (4, 648), (5, 1944), (6, 648), (7, 540), (8, 243), (9, -153), (10, 3)],
[(0, 2592), (1, 10368), (2, 1296), (3, 31104), (4, 2592), (5, 7776), (6, 82944), (7, 8640), (8, 62208), (9, -16128), (10, 6), (11, 6)],
[(0, 3888), (1, 34992), (2, 1296), (3, 236196), (4, 5832), (5, 17496), (6, 1417176), (7, 43740), (8, 1594323), (9, 177147), (10, 9), (11, 18), (12, 36)],
[(3, 1296), (6, 23328), (8, 58320), (9, 81648), (13, 3888)],
[(0, 1296), (1, 1296), (3, 972), (4, 1296), (5, 1296), (6, 648), (7, 864), (8, 324), (9, -180), (13, 972), (14, 24)],
[(4, 1296), (7, 648), (8, 162), (9, -54), (15, 6)],
[(1, 2592), (3, 3888), (5, 1296), (6, 3888), (7, 1944), (8, 2106), (9, -1062), (13, 4860), (14, 48), (15, -6), (16, 12)],
[(1, 1296), (3, 1944), (6, 1944), (7, 1296), (8, 1296), (9, -504), (13, 1944), (17, 144)],
[(4, 1296), (7, 2592), (8, 10368), (9, 3456), (15, 12), (18, 36)],
[(4, 1296), (7, 5832), (8, 118098), (9, 118098), (15, 18), (18, 108), (19, 72)],
[(7, 1296), (8, 972), (9, 108), (20, 108)],
[(3, 1296), (6, 2592), (8, 2160), (9, -432), (13, 1296), (21, 864)],
[(3, 1296), (6, 10368), (8, 17280), (9, 10368), (13, 2592), (21, -17280), (22, 864)],
[(3, 9072), (6, 290304), (8, 967680), (9, 2128896), (13, 36288), (21, 4451328), (22, -212544), (23, 10368)],
[(7, 154224), (8, 1850688), (9, 2261952), (20, 25704), (21, -5397840), (22, 242352), (23, 15984), (24, 1512)],
[(4, 154224), (7, 1233792), (8, 78962688), (9, 131604480), (15, 2856), (18, 25704), (19, 34272), (21, -21334320), (22, 869040), (23, 281520), (24, 3024), (25, 3024)],
[(1, 154224), (3, 2082024), (6, 18738216), (7, 462672), (8, 37476432), (9, 31230360), (13, 6246072), (17, 51408), (20, 38556), (21, -43928136), (22, 2140776), (23, 258120), (24, 6804), (25, 4536), (26, 4536)],
[(0, 154224), (1, 616896), (3, 1850688), (4, 308448), (5, 308448), (6, 4935168), (7, 822528), (8, 4935168), (9, -548352), (13, 3701376), (14, 11424), (16, 5712), (19, 5712), (21, 15825096), (22, -649128), (23, -86808), (24, -1008), (26, 1008), (27, 504)],
[(1, 616896), (3, 3701376), (5, 154224), (6, 14805504), (7, 925344), (8, 16039296), (9, -137088), (13, 9253440), (14, 11424), (15, -1428), (16, 11424), (18, -4284), (19, 17136), (21, 43825320), (22, -1776024), (23, -199944), (24, -2520), (25, 756), (26, 3024), (27, 1512), (28, 2268)],
[(1, 771120), (3, 4626720), (6, 18506880), (7, 1542240), (8, 24675840), (9, 5483520), (13, 9253440), (17, 171360), (20, 64260), (21, -16150680), (22, 911880), (23, 253800), (24, 7560), (25, 5670), (26, 7560), (28, -8694), (29, 1512)],
[(1, 771120), (3, 18506880), (6, 296110080), (7, 3084480), (8, 789626880), (9, 1140572160), (13, 74027520), (17, 342720), (20, 385560), (21, -176072400), (22, 8164080), (23, 5235120), (24, 90720), (25, 56700), (26, 45360), (28, 52164), (29, -15120), (30, 6048)],
[(0, 771120), (1, 6940080), (3, 46845540), (4, 2313360), (5, 2313360), (6, 281073240), (7, 13880160), (8, 421609860), (9, 140536620), (13, 140536620), (14, 128520), (16, 128520), (19, 257040), (21, 418332600), (22, -15514200), (23, -1037880), (24, -22680), (25, 34020), (26, 45360), (27, 22680), (28, 102060), (29, -6048), (30, 33264), (31, 3024)],
[(0, 116439120), (1, 1863025920), (3, 22356311040), (4, 465756480), (5, 465756480), (6, 238467317760), (7, 4968069120), (8, 476934635520), (9, 370949160960), (13, 89425244160), (14, 34500480), (16, 51750720), (19, 155252160), (21, 21191919840), (22, 1253106720), (23, 1460544480), (25, 41096160), (26, 27397440), (27, 13698720), (28, 123288480), (29, -14611968), (30, 80365824), (31, 7064064), (32, 1209600)],
[(0, 118395297216), (1, 1894324755456), (2, 29598824304), (3, 22731897065472), (4, 236790594432), (5, 710371783296), (6, 242473568698368), (7, 3157207925760), (8, 363710353047552), (9, 175119799615488), (10, 274063188), (11, 822189564), (12, 3288758256), (13, 40402395174960), (16, 16443791280), (17, -98662747680), (18, -16443791280), (19, 65775165120), (20, -12332843460), (21, -4689769273056), (22, 1367340396816), (23, 926895520128), (24, -7496434260), (25, 21522020940), (26, 4352768280), (27, 8705536560), (28, 106642822860), (29, -12187751184), (30, 62679863232), (31, 5553863280), (32, 895825980), (33, 83807056620)]]
def L (i : Fin n) : Sparse n := L0.getD i.val []
def d0 : Vec := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 7, 119, 119, 119, 119, 119, 595, 595, 595, 89845, 22838599]
def d (i : Fin n) : ℤ := d0.getD i.val 0
def value : ℤ := -28121945061037757957201581877265677763061708733620968168274733839969203309842298252734872762548305249538392156544801177600
private theorem row0 : times (d 0) (load A (0 : Fin n)) = timesRows U (L 0) := by decide +kernel
private theorem row1 : times (d 1) (load A (1 : Fin n)) = timesRows U (L 1) := by decide +kernel
private theorem row2 : times (d 2) (load A (2 : Fin n)) = timesRows U (L 2) := by decide +kernel
private theorem row3 : times (d 3) (load A (3 : Fin n)) = timesRows U (L 3) := by decide +kernel
private theorem row4 : times (d 4) (load A (4 : Fin n)) = timesRows U (L 4) := by decide +kernel
private theorem row5 : times (d 5) (load A (5 : Fin n)) = timesRows U (L 5) := by decide +kernel
private theorem row6 : times (d 6) (load A (6 : Fin n)) = timesRows U (L 6) := by decide +kernel
private theorem row7 : times (d 7) (load A (7 : Fin n)) = timesRows U (L 7) := by decide +kernel
private theorem row8 : times (d 8) (load A (8 : Fin n)) = timesRows U (L 8) := by decide +kernel
private theorem row9 : times (d 9) (load A (9 : Fin n)) = timesRows U (L 9) := by decide +kernel
private theorem row10 : times (d 10) (load A (10 : Fin n)) = timesRows U (L 10) := by decide +kernel
private theorem row11 : times (d 11) (load A (11 : Fin n)) = timesRows U (L 11) := by decide +kernel
private theorem row12 : times (d 12) (load A (12 : Fin n)) = timesRows U (L 12) := by decide +kernel
private theorem row13 : times (d 13) (load A (13 : Fin n)) = timesRows U (L 13) := by decide +kernel
private theorem row14 : times (d 14) (load A (14 : Fin n)) = timesRows U (L 14) := by decide +kernel
private theorem row15 : times (d 15) (load A (15 : Fin n)) = timesRows U (L 15) := by decide +kernel
private theorem row16 : times (d 16) (load A (16 : Fin n)) = timesRows U (L 16) := by decide +kernel
private theorem row17 : times (d 17) (load A (17 : Fin n)) = timesRows U (L 17) := by decide +kernel
private theorem row18 : times (d 18) (load A (18 : Fin n)) = timesRows U (L 18) := by decide +kernel
private theorem row19 : times (d 19) (load A (19 : Fin n)) = timesRows U (L 19) := by decide +kernel
private theorem row20 : times (d 20) (load A (20 : Fin n)) = timesRows U (L 20) := by decide +kernel
private theorem row21 : times (d 21) (load A (21 : Fin n)) = timesRows U (L 21) := by decide +kernel
private theorem row22 : times (d 22) (load A (22 : Fin n)) = timesRows U (L 22) := by decide +kernel
private theorem row23 : times (d 23) (load A (23 : Fin n)) = timesRows U (L 23) := by decide +kernel
private theorem row24 : times (d 24) (load A (24 : Fin n)) = timesRows U (L 24) := by decide +kernel
private theorem row25 : times (d 25) (load A (25 : Fin n)) = timesRows U (L 25) := by decide +kernel
private theorem row26 : times (d 26) (load A (26 : Fin n)) = timesRows U (L 26) := by decide +kernel
private theorem row27 : times (d 27) (load A (27 : Fin n)) = timesRows U (L 27) := by decide +kernel
private theorem row28 : times (d 28) (load A (28 : Fin n)) = timesRows U (L 28) := by decide +kernel
private theorem row29 : times (d 29) (load A (29 : Fin n)) = timesRows U (L 29) := by decide +kernel
private theorem row30 : times (d 30) (load A (30 : Fin n)) = timesRows U (L 30) := by decide +kernel
private theorem row31 : times (d 31) (load A (31 : Fin n)) = timesRows U (L 31) := by decide +kernel
private theorem row32 : times (d 32) (load A (32 : Fin n)) = timesRows U (L 32) := by decide +kernel
private theorem row33 : times (d 33) (load A (33 : Fin n)) = timesRows U (L 33) := by decide +kernel
private theorem rows (i : Fin n) : times (d i) (load A i) = timesRows U (L i) := by
  fin_cases i
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25
  · exact row26
  · exact row27
  · exact row28
  · exact row29
  · exact row30
  · exact row31
  · exact row32
  · exact row33
theorem determinant : (mat A : Matrix (Fin n) (Fin n) ℤ).det = value := by
  apply scaled_lu A U L d value _ _ rows
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms determinant
end PaperI.IntegerRows.ResidualC5


namespace PaperI.IntegerRows.ResidualC5
open PaperII.FChart
open PaperII.DChart (atZeroInt)
def rpA (i : Fin 34) : Fin 34 := ([0, 1, 2, 3, 4, 5, 6, 7, 14, 22, 10, 18, 26, 27, 8, 12, 13, 9, 20, 28, 15, 11, 19, 32, 23, 33, 25, 16, 21, 17, 30, 24, 29, 31] : List (Fin 34)).getD i.val 0
def rpB (i : Fin 34) : Fin 34 := ([0, 1, 2, 3, 4, 5, 6, 7, 14, 17, 10, 21, 15, 16, 8, 20, 27, 29, 11, 22, 18, 28, 9, 24, 31, 26, 12, 13, 19, 32, 30, 33, 23, 25] : List (Fin 34)).getD i.val 0
def rp : Equiv.Perm (Fin 34) :=
  ⟨rpA, rpB, by unfold Function.LeftInverse; decide +kernel,
    by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩
def cpA (i : Fin 34) : Fin 34 := ([1, 5, 0, 12, 2, 4, 23, 7, 27, 30, 3, 9, 19, 22, 10, 6, 20, 11, 13, 24, 8, 33, 26, 18, 16, 25, 14, 21, 15, 17, 28, 29, 31, 32] : List (Fin 34)).getD i.val 0
def cpB (i : Fin 34) : Fin 34 := ([2, 0, 4, 10, 5, 1, 15, 7, 20, 11, 14, 17, 3, 18, 26, 28, 24, 29, 23, 12, 16, 27, 13, 6, 19, 25, 22, 8, 30, 31, 9, 32, 33, 21] : List (Fin 34)).getD i.val 0
def cp : Equiv.Perm (Fin 34) :=
  ⟨cpA, cpB, by unfold Function.LeftInverse; decide +kernel,
    by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩
private theorem literal_0 : ∀ j : Fin 34, treeMatrix .C5 (rp 0) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 0 j) := by decide +kernel
private theorem literal_1 : ∀ j : Fin 34, treeMatrix .C5 (rp 1) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 1 j) := by decide +kernel
private theorem literal_2 : ∀ j : Fin 34, treeMatrix .C5 (rp 2) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 2 j) := by decide +kernel
private theorem literal_3 : ∀ j : Fin 34, treeMatrix .C5 (rp 3) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 3 j) := by decide +kernel
private theorem literal_4 : ∀ j : Fin 34, treeMatrix .C5 (rp 4) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 4 j) := by decide +kernel
private theorem literal_5 : ∀ j : Fin 34, treeMatrix .C5 (rp 5) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 5 j) := by decide +kernel
private theorem literal_6 : ∀ j : Fin 34, treeMatrix .C5 (rp 6) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 6 j) := by decide +kernel
private theorem literal_7 : ∀ j : Fin 34, treeMatrix .C5 (rp 7) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 7 j) := by decide +kernel
private theorem literal_8 : ∀ j : Fin 34, treeMatrix .C5 (rp 8) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 8 j) := by decide +kernel
private theorem literal_9 : ∀ j : Fin 34, treeMatrix .C5 (rp 9) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 9 j) := by decide +kernel
private theorem literal_10 : ∀ j : Fin 34, treeMatrix .C5 (rp 10) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 10 j) := by decide +kernel
private theorem literal_11 : ∀ j : Fin 34, treeMatrix .C5 (rp 11) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 11 j) := by decide +kernel
private theorem literal_12 : ∀ j : Fin 34, treeMatrix .C5 (rp 12) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 12 j) := by decide +kernel
private theorem literal_13 : ∀ j : Fin 34, treeMatrix .C5 (rp 13) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 13 j) := by decide +kernel
private theorem literal_14 : ∀ j : Fin 34, treeMatrix .C5 (rp 14) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 14 j) := by decide +kernel
private theorem literal_15 : ∀ j : Fin 34, treeMatrix .C5 (rp 15) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 15 j) := by decide +kernel
private theorem literal_16 : ∀ j : Fin 34, treeMatrix .C5 (rp 16) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 16 j) := by decide +kernel
private theorem literal_17 : ∀ j : Fin 34, treeMatrix .C5 (rp 17) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 17 j) := by decide +kernel
private theorem literal_18 : ∀ j : Fin 34, treeMatrix .C5 (rp 18) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 18 j) := by decide +kernel
private theorem literal_19 : ∀ j : Fin 34, treeMatrix .C5 (rp 19) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 19 j) := by decide +kernel
private theorem literal_20 : ∀ j : Fin 34, treeMatrix .C5 (rp 20) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 20 j) := by decide +kernel
private theorem literal_21 : ∀ j : Fin 34, treeMatrix .C5 (rp 21) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 21 j) := by decide +kernel
private theorem literal_22 : ∀ j : Fin 34, treeMatrix .C5 (rp 22) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 22 j) := by decide +kernel
private theorem literal_23 : ∀ j : Fin 34, treeMatrix .C5 (rp 23) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 23 j) := by decide +kernel
private theorem literal_24 : ∀ j : Fin 34, treeMatrix .C5 (rp 24) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 24 j) := by decide +kernel
private theorem literal_25 : ∀ j : Fin 34, treeMatrix .C5 (rp 25) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 25 j) := by decide +kernel
private theorem literal_26 : ∀ j : Fin 34, treeMatrix .C5 (rp 26) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 26 j) := by decide +kernel
private theorem literal_27 : ∀ j : Fin 34, treeMatrix .C5 (rp 27) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 27 j) := by decide +kernel
private theorem literal_28 : ∀ j : Fin 34, treeMatrix .C5 (rp 28) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 28 j) := by decide +kernel
private theorem literal_29 : ∀ j : Fin 34, treeMatrix .C5 (rp 29) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 29 j) := by decide +kernel
private theorem literal_30 : ∀ j : Fin 34, treeMatrix .C5 (rp 30) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 30 j) := by decide +kernel
private theorem literal_31 : ∀ j : Fin 34, treeMatrix .C5 (rp 31) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 31 j) := by decide +kernel
private theorem literal_32 : ∀ j : Fin 34, treeMatrix .C5 (rp 32) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 32 j) := by decide +kernel
private theorem literal_33 : ∀ j : Fin 34, treeMatrix .C5 (rp 33) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 33 j) := by decide +kernel
theorem actual_abs_det :
    |(minorMatrix .C5 (modelStates .C5)).det| = expected .C5 := by
  have hdet : (mat A : Matrix (Fin 34) (Fin 34) ℤ).det = value := by
    exact @Eq.ndrec ℕ n (fun k => (mat A : Matrix (Fin k) (Fin k) ℤ).det = value) determinant 34 rfl
  refine link_integer .C5 A value rp cp ?_ hdet (by decide +kernel)
  intro i
  fin_cases i
  · exact literal_0
  · exact literal_1
  · exact literal_2
  · exact literal_3
  · exact literal_4
  · exact literal_5
  · exact literal_6
  · exact literal_7
  · exact literal_8
  · exact literal_9
  · exact literal_10
  · exact literal_11
  · exact literal_12
  · exact literal_13
  · exact literal_14
  · exact literal_15
  · exact literal_16
  · exact literal_17
  · exact literal_18
  · exact literal_19
  · exact literal_20
  · exact literal_21
  · exact literal_22
  · exact literal_23
  · exact literal_24
  · exact literal_25
  · exact literal_26
  · exact literal_27
  · exact literal_28
  · exact literal_29
  · exact literal_30
  · exact literal_31
  · exact literal_32
  · exact literal_33
#print axioms actual_abs_det
end PaperI.IntegerRows.ResidualC5


namespace PaperI.IntegerRows.ResidualC4
abbrev n : ℕ := 34
def A : List Vec := [[1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 1296, 1296, 1296, 1296, 0, 0, 5184, 3240, 4536, 648, 2160, 0, 324, 162, 540, 1188, 648, 324, 1512, 648, 702, 864, 2592, 3888, 324, 1836, 243, 108],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 1296, 0, 0, 0, 1296, 0, 0, 0, 0, 1296, 1296, 1728, 2160, 0, 0, 1296, 1296, 1296, 0, 2592, 0, 1296, 0, 1296, 864],
[0, 1296, 0, 3888, 11664, 3888, 0, 11664, 34992, 78732, 11664, 23328, 0, 236196, 34992, 34992, 104976, 34992, 183708, 236196, 944784, 708588, 69984, 104976, 393660, 131220, 551124, 314928, 472392, 104976, 708588, 209952, 1180980, 1417176],
[0, 0, 0, 0, 0, 1296, 0, 0, 0, 0, 1296, 648, 0, 0, 0, 1296, 1296, 432, 216, 108, 108, 162, 648, 432, 324, 324, 216, 432, 0, 0, 108, 648, 54, 24],
[0, 0, 0, 0, 0, 1296, 0, 0, 0, 0, 2592, 2592, 0, 0, 0, 5184, 10368, 3456, 6912, 6912, 13824, 10368, 5184, 6912, 10368, 5184, 13824, 13824, 0, 0, 13824, 10368, 13824, 12288],
[0, 0, 0, 0, 1296, 0, 0, 0, 2592, 7776, 0, 2592, 0, 15552, 0, 0, 0, 5184, 17280, 20736, 50688, 41472, 5184, 10368, 24192, 12096, 34560, 20736, 31104, 5184, 41472, 10368, 55296, 55296],
[0, 0, 0, 0, 0, 1296, 0, 0, 0, 0, 3888, 5832, 0, 0, 0, 11664, 34992, 11664, 52488, 78732, 236196, 118098, 17496, 34992, 78732, 26244, 157464, 104976, 0, 0, 236196, 52488, 354294, 472392],
[0, 0, 0, 0, 1296, 0, 0, 0, 1296, 1944, 0, 1296, 0, 1944, 0, 0, 0, 1296, 1080, 648, 792, 1296, 1296, 1296, 1512, 1512, 1080, 1296, 1944, 1296, 648, 1296, 432, 216],
[0, 0, 0, 0, 1296, 0, 0, 0, 3888, 17496, 0, 3888, 0, 52488, 0, 0, 0, 11664, 87480, 157464, 577368, 314928, 11664, 34992, 122472, 40824, 262440, 104976, 157464, 11664, 472392, 34992, 944784, 1417176],
[0, 0, 0, 0, 0, 0, 0, 0, 1296, 3888, 0, 0, 0, 5832, 0, 0, 0, 0, 2592, 1944, 3672, 5508, 1296, 1296, 4752, 3240, 3672, 2592, 7776, 2592, 2592, 2592, 2268, 1296],
[0, 1296, 0, 1296, 1296, 1296, 0, 1296, 1296, 972, 1296, 864, 0, 972, 1296, 1296, 1296, 432, 252, 108, 144, 324, 864, 432, 540, 540, 252, 432, 648, 1296, 108, 864, 60, 24],
[0, 0, 0, 1296, 2592, 0, 0, 2592, 3888, 3888, 1296, 1944, 0, 4860, 3888, 2592, 3888, 1296, 1296, 648, 1044, 2106, 2808, 1728, 2916, 2376, 1548, 2160, 3888, 5184, 756, 3672, 486, 216],
[0, 1296, 0, 2592, 5184, 2592, 0, 5184, 10368, 15552, 5184, 6912, 0, 31104, 10368, 10368, 20736, 6912, 16128, 13824, 36864, 41472, 13824, 13824, 34560, 17280, 32256, 27648, 41472, 20736, 27648, 27648, 30720, 24576],
[0, 0, 0, 0, 0, 0, 0, 1296, 2592, 3888, 0, 0, 0, 7776, 3888, 1296, 3888, 0, 1620, 972, 2484, 4536, 1944, 1296, 4968, 2592, 2916, 3024, 7776, 6480, 1620, 4752, 1296, 648],
[0, 0, 1296, 1296, 1296, 0, 3888, 3240, 2592, 1944, 648, 648, 7776, 2916, 5832, 1512, 2592, 324, 378, 162, 333, 810, 1188, 540, 1242, 864, 522, 792, 1944, 4212, 216, 1836, 135, 54],
[1296, 1296, 2592, 1944, 1296, 648, 3888, 2592, 1620, 972, 864, 540, 5184, 1134, 3240, 1080, 1296, 216, 144, 54, 90, 243, 648, 252, 432, 378, 162, 288, 648, 1944, 60, 756, 33, 12],
[0, 0, 0, 1296, 5184, 0, 0, 5184, 15552, 31104, 2592, 7776, 0, 77760, 15552, 10368, 31104, 10368, 41472, 41472, 133632, 134784, 22464, 27648, 93312, 38016, 99072, 69120, 124416, 41472, 96768, 58752, 124416, 110592],
[1296, 2592, 5184, 7776, 10368, 2592, 15552, 20736, 25920, 31104, 6912, 8640, 41472, 72576, 51840, 17280, 41472, 6912, 18432, 13824, 46080, 62208, 20736, 16128, 55296, 24192, 41472, 36864, 82944, 62208, 30720, 48384, 33792, 24576],
[0, 0, 1296, 2592, 5184, 0, 7776, 12960, 20736, 31104, 2592, 5184, 31104, 93312, 46656, 12096, 41472, 5184, 24192, 20736, 85248, 103680, 19008, 17280, 79488, 27648, 66816, 50688, 124416, 67392, 55296, 58752, 69120, 55296],
[1296, 3888, 7776, 17496, 34992, 5832, 34992, 69984, 131220, 236196, 23328, 43740, 139968, 826686, 262440, 87480, 314928, 52488, 314928, 354294, 1771470, 1594323, 157464, 183708, 944784, 275562, 1062882, 629856, 1417176, 472392, 1180980, 551124, 1948617, 2125764],
[0, 0, 1296, 3888, 11664, 0, 11664, 29160, 69984, 157464, 5832, 17496, 69984, 708588, 157464, 40824, 209952, 26244, 275562, 354294, 2184813, 1771470, 96228, 131220, 905418, 209952, 1141614, 577368, 1417176, 341172, 1417176, 446148, 2657205, 3188646],
[0, 0, 0, 1296, 7776, 0, 0, 7776, 34992, 104976, 3888, 17496, 0, 393660, 34992, 23328, 104976, 34992, 314928, 472392, 2283228, 1535274, 75816, 139968, 708588, 192456, 1128492, 524880, 944784, 139968, 1653372, 297432, 3188646, 4251528]]
def U : List Vec := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 192, 120, 168, 24, 80, 0, 12, 6, 20, 44, 24, 12, 56, 24, 26, 32, 96, 144, 12, 68, 9, 4],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 3, 3, 4, 5, 0, 0, 3, 3, 3, 0, 6, 0, 3, 0, 3, 2],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 6, 2, -3, 0, 36, 18, 4, 6, 9, -6, 18, 18, 0, 6, 27, 12, 54, 72],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 216, 216, 72, 36, 18, 18, 27, 108, 72, 54, 54, 36, 72, 0, 0, 18, 108, 9, 4],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 216, 72, 252, 270, 558, 405, 108, 216, 378, 162, 540, 504, 0, 0, 558, 324, 567, 508],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 3, 9, 52, 27, 9, 18, 15, -6, 33, 36, 0, 9, 45, 18, 69, 78],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 72, 150, 540, 225, 0, 24, 108, 18, 300, 144, 0, 0, 540, 36, 903, 1288],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 24, -99, 0, -48, -36, 42, -12, -72, -108, 0, 108, -36, 267, 604],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 143, 873, 0, 354, 270, -326, 146, 522, 873, 0, -594, 258, -1321, -3311],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -357, 1716, 4788, 5872, -2480, 10768, 15204, -7650, 3432, 7788, 7416, -12547, -39974],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 397854, 1139460, 1358313, -600310, 2448982, 3520818, -1648575, 787140, 1688247, 1722972, -2992422, -9393805],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2018886, 6139293, -2186677, 12706357, 12841668, -8004726, 2165112, 10156050, 4984662, -17759421, -57885934],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 28431, 76761, -497985, -194940, 405486, -217080, -325890, 132480, 1874621, 6369318],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1459188, -10033710, -4330800, 7871904, -3967056, -6881058, 2124108, 35017769, 118851588],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 605832, 2741580, -8595558, 4766688, -6283062, 3354408, -21796259, -74240982],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 106428468, -342532314, 192970080, -283965714, 148428552, -827443729, -2814340154],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3358422, 12728160, 21986130, -10224420, 134512387, 575855674],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3501216, 7986198, -4257648, 49271907, 208988612],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -23658, 95640, -492629, -2123932],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9480, -46129, -184970],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -58, 3067],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]
def L0 : List (Sparse n) := [[(0, 1296)],
[(1, 1296)],
[(2, 1296)],
[(3, 1296)],
[(4, 1296)],
[(5, 1296)],
[(6, 1296)],
[(7, 1296)],
[(8, 1296)],
[(9, 1296)],
[(10, 1296)],
[(11, 1296)],
[(6, 1296), (7, 1296), (8, 1296), (9, 1296), (12, 27)],
[(9, 1296), (13, 432)],
[(1, 1296), (3, 3888), (4, 11664), (5, 3888), (7, 11664), (8, 34992), (9, 78732), (10, 11664), (11, 23328), (13, 78732), (14, 17496)],
[(5, 1296), (10, 1296), (11, 648), (15, 6)],
[(5, 1296), (10, 2592), (11, 2592), (15, 24), (16, 24)],
[(4, 1296), (8, 2592), (9, 7776), (11, 2592), (13, 5184), (17, 576)],
[(5, 1296), (10, 3888), (11, 5832), (15, 54), (16, 108), (18, 324)],
[(4, 1296), (8, 1296), (9, 1944), (11, 1296), (13, 648), (17, 144), (18, -18), (19, 18)],
[(4, 1296), (8, 3888), (9, 17496), (11, 3888), (13, 17496), (17, 1296), (18, 432), (19, 4752), (20, 648)],
[(8, 185328), (9, 555984), (13, 277992), (18, -6435), (19, 68211), (20, 8748), (21, 108)],
[(1, 22054032), (3, 22054032), (4, 22054032), (5, 22054032), (7, 22054032), (8, 22054032), (9, 16540524), (10, 22054032), (11, 14702688), (13, 5513508), (14, 11027016), (16, -204204), (18, 1004003), (19, -18361343), (20, -2826012), (21, -799992), (22, 3432)],
[(3, 974920538592), (4, 1949841077184), (7, 1949841077184), (8, 2924761615776), (9, 2924761615776), (10, 974920538592), (11, 1462380807888), (13, 1218650673240), (14, 1462380807888), (15, -4513521012), (16, -22567605060), (18, 104939363529), (19, -2122483255893), (20, -348172379604), (21, -136266586416), (22, 585694824), (23, 816816)],
[(1, 9648301110175728), (3, 19296602220351456), (4, 38593204440702912), (5, 19296602220351456), (7, 38593204440702912), (8, 77186408881405824), (9, 115779613322108736), (10, 38593204440702912), (11, 51457605920937216), (13, 77186408881405824), (14, 38593204440702912), (16, -357344485562064), (18, 1310263113727568), (19, -38116745126620160), (20, -7111904936431008), (21, -4238617560836832), (22, 18249416451552), (23, 52072020000), (24, 36108168096)],
[(7, 15788129089378464), (8, 31576258178756928), (9, 47364387268135392), (13, 31576258178756928), (14, 23682193634067696), (15, -146186380457208), (16, -292372760914416), (17, -1754236565486496), (18, 1114671150986211), (19, -25454703497111343), (20, -4773547577237292), (21, -2905631492882004), (22, 12512553794208), (23, 37058144760), (24, -426505146368), (25, 24499142024)],
[(2, 7039342600177550094432), (3, 7039342600177550094432), (4, 7039342600177550094432), (6, 21118027800532650283296), (7, 17598356500443875236080), (8, 14078685200355100188864), (9, 10559013900266325141648), (10, 3519671300088775047216), (11, 3519671300088775047216), (12, 219979456255548440451), (13, -3519671300088775047216), (14, -2639753475066581285412), (15, 38021140587378742794), (16, 19010570293689371397), (17, 325895490748960652520), (18, -70610689662274808046), (19, 1993394085081142657914), (20, 479499379395673575456), (21, 456751138736398486599), (22, -1963396624381288668), (23, -9240660279871020), (24, 215796673855491190), (25, -12235073644707298), (26, 67002091042887)],
[(0, 6396988509226148293214891136), (1, 6396988509226148293214891136), (2, 12793977018452296586429782272), (3, 9595482763839222439822336704), (4, 6396988509226148293214891136), (5, 3198494254613074146607445568), (6, 19190965527678444879644673408), (7, 12793977018452296586429782272), (8, 7996235636532685366518613920), (9, 4797741381919611219911168352), (10, 4264659006150765528809927424), (11, 2665411878844228455506204640), (12, 133270593942211422775310232), (13, -3465035442497496992158066032), (14, -3198494254613074146607445568), (15, 39487583390284866007499328), (16, 29615687542713649505624496), (17, 276413083731994062052495296), (18, -136149896897753027588357058), (19, 3181629765873473318416742730), (20, 645711732938862752099903784), (21, 471656408100039305762989968), (22, -2027174014325775129411168), (23, -8114999824438705310112), (24, 178288415063263125011776), (25, -10095550099268943159004), (26, -271961554545169375887), (27, 8147387268724016313)],
[(3, 337709170064753387097061338487728), (4, 1350836680259013548388245353950912), (7, 1350836680259013548388245353950912), (8, 4052510040777040645164736061852736), (9, 8105020081554081290329472123705472), (10, 675418340129506774194122676975456), (11, 2026255020388520322582368030926368), (13, 6754183401295067741941226769754560), (14, 2026255020388520322582368030926368), (15, -6253873519717655316612247009032), (16, -12507747039435310633224494018064), (19, -994365889635107195341347274436088), (20, -239046661949487440283933861198384), (21, -225093140776740191235268773671856), (22, 970292343739603805839134895536), (23, 3580432028087671510897510224), (24, 50373752586293197999573631248), (25, -2599423911870400087410273952), (26, 185380407698423991765992280), (27, -3293807102400273945839496), (28, 2820541670734633286249952)],
[(0, 147022024896860451826092750771970872528), (1, 294044049793720903652185501543941745056), (2, 588088099587441807304371003087883490112), (3, 882132149381162710956556504631825235168), (4, 1176176199174883614608742006175766980224), (5, 294044049793720903652185501543941745056), (6, 1764264298762325421913113009263650470336), (7, 2352352398349767229217484012351533960448), (8, 2940440497937209036521855015439417450560), (9, 3528528597524650843826226018527300940672), (10, 784117466116589076405828004117177986816), (11, 980146832645736345507285005146472483520), (12, 24503670816143408637682125128661812088), (13, 1764264298762325421913113009263650470336), (14, 882132149381162710956556504631825235168), (15, -1815086727121733973161638898419393488), (16, -9982976999169536852389013941306664184), (17, -14520693816973871785293111187355147904), (18, 24654928043403553135445595036863428212), (19, -785176266707410087890172293474589299684), (20, -155158182883469063551943174085864797184), (21, -106265130810335501136556751652461745384), (22, 457433071675955543047563632221210080), (23, 1489796042713496719547383207170000), (24, 7985638266258579562003197438761152), (25, -380113656728923469949914776026568), (26, -137431202834350681782921149392638), (27, 3628528918398395102109123867762), (28, -15232463627448405488207390148816), (29, 43777114638023587216285729063224)],
[(2, 397188168149140558411068793585522199405088), (3, 794376336298281116822137587171044398810176), (4, 1588752672596562233644275174342088797620352), (6, 2383129008894843350466412761513133196430528), (7, 3971881681491405584110687935855221994050880), (8, 6355010690386248934577100697368355190481408), (9, 9532516035579373401865651046052532785722112), (10, 794376336298281116822137587171044398810176), (11, 1588752672596562233644275174342088797620352), (12, 49648521018642569801383599198190274925636), (13, 7546575194833670609810307078124921788696672), (14, 2978911261118554188083015951891416495538160), (15, -15936562302280331047357698508061075902056), (16, -26356622269155932116783885994101010145708), (17, -147106728944126132744840293920563777557440), (18, 10726532318842530512644604765041108780230), (19, -1577413195573785844245193735019045339766966), (20, -402691811504742480160613517868564270803216), (21, -409765871276094082440789936921209939618076), (22, 1763883425883000933794700545876746064352), (23, 7419433669225879916111608154954062152), (24, 22207744198779748638814577938771394384), (25, -876725358754140265098576761982442220), (26, -228360386943235851310660340827136997), (27, 7397394543516089764348668153433251), (28, -94374277995347789456043184959368568), (29, 282573978802669251549921666814933716), (30, 605028909040577991053879632806464496)],
[(0, 2088150596016081629086459004143618709672349312), (1, 6264451788048244887259377012430856129017047936), (2, 12528903576096489774518754024861712258034095872), (3, 28190033046217101992667196555938852580576715712), (4, 56380066092434203985334393111877705161153431424), (5, 9396677682072367330889065518646284193525571904), (6, 56380066092434203985334393111877705161153431424), (7, 112760132184868407970668786223755410322306862848), (8, 211425247846628264945003974169541394354325367840), (9, 380565446123930876901007153505174509837785662112), (10, 37586710728289469323556262074585136774102287616), (11, 70475082615542754981667991389847131451441789280), (12, 1174584710259045916361133189830785524190696488), (13, 397009632067557519730063018162805507176455412944), (14, 112760132184868407970668786223755410322306862848), (15, -522037649004020407271614751035904677418087328), (16, -696050198672027209695486334714539569890783104), (17, -5916426688712231282411633845073586344071656384), (18, -2048272720050496736864321766217264880147356530), (19, -11568209291471035552803629656635915455841087942), (20, -5087433335835800274360847017233935851085474584), (21, -7605269765659969629612345568787810100687280224), (22, 32700246777084544311852084044546696948983200), (23, 172378785593086147052728192047230732723616), (24, -291471458232689675553238852264225572721952), (25, 27099600203609304426484699739716926268436), (26, 28570552450100436480732843895579525990965), (27, -618933576688644103561941222812649708915), (28, -8133360218314077834283993953415880100480), (29, 25155951925551462712336968873418844722752), (30, 129698837173210622786238069125456181078528), (31, 176528074732951359293808352704676533068928)],
[(2, 2425939663018683069085739137166851148001699936), (3, 7277818989056049207257217411500553444005099808), (4, 21833456967168147621771652234501660332015299424), (6, 21833456967168147621771652234501660332015299424), (7, 54583642417920369054429130586254150830038248560), (8, 131000741803008885730629913407009961992091796544), (9, 294751669056769992893917305165772414482206542224), (10, 10916728483584073810885826117250830166007649712), (11, 32750185450752221432657478351752490498022949136), (12, 682295530224004613180364132328176885375478107), (13, 414835682376194804813661392455531546308290689056), (14, 90063009989568608939808065467319348869563110124), (15, -555944506108448203332148552267403388083722902), (16, -379053072346669229544646740182320491875265615), (17, -7075657350471158951500072483403315848338291480), (18, -4582330474590845797161951703537385501780988768), (19, 46328708842370683611012379355616949006976908500), (20, 7877235316049010525026654121383271909478713312), (21, 3666855665096640177195436807074407843181765291), (22, -15895692337849951890264066434207017599967404), (23, 23349216202464149122865391817209831598812), (24, -5872096971675114339157713377159579618343962), (25, 328532652694775151780006921634006567672010), (26, 18816475184102839216248742458568507614684), (27, -480813666051633332567896237719534429123), (28, -14873978462020199557326302068147717114488), (29, 46159750060146596304482148357755928605172), (30, 564689763203211795781815693647215017499560), (31, -2584319094068427620249797281139786598089968), (32, 15354048500118247272694551501056019924061392)],
[(3, 60403447165061149144407545182992808887113033760), (4, 362420682990366894866445271097956853322678202560), (7, 362420682990366894866445271097956853322678202560), (8, 1630893073456651026899003719940805839952051911520), (9, 4892679220369953080697011159822417519856155734560), (10, 181210341495183447433222635548978426661339101280), (11, 815446536728325513449501859970402919976025955760), (13, 6115849025462441350871263949778021899820194668200), (14, 815446536728325513449501859970402919976025955760), (15, -2516810298544214547683647715958033703629709740), (16, 2516810298544214547683647715958033703629709740), (18, -24538900410806091839915565230590828610389669965), (19, 1119351380277539420082302321672335489689313406865), (20, 263103476593968274638621326614382138710213502820), (21, 246514003669433461618110560124644537109753160080), (22, -1062566204649205600460289169445491456766412840), (23, -3521605717351473757786804716700444244742480), (24, -147025659812435421399957772371880388248331360), (25, 7891195223655007885998528321143983263991520), (26, -1429584834771798614732397389056810661063880), (27, 30489109085068996814956170509990348761560), (28, -34460350874571854955121026351679446472800), (29, 104496452013633381358106655789402181534080), (30, 10411660607210321833300382679773889954342000), (31, -95579922463646970639455529333178667853809232), (32, -1104716035013558336600033235778000302213023184), (33, 5427353871655166769847680706321529728177601105808)]]
def L (i : Fin n) : Sparse n := L0.getD i.val []
def d0 : Vec := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 143, 17017, 752253502, 7444676782543, 12182198371434, 5431591512482677542, 4935947923785608250937416, 260578063321568971525510292043, 113442920445108373322602431151212093, 306472351966929443218417279001174536578, 1611227311740803726146959108135508263636072, 1871867023934169034788378963863311070988966, 46607598121189158290437920665889513030179810]
def d (i : Fin n) : ℤ := d0.getD i.val 0
def value : ℤ := 142732592902645906662816557907097707079371185661390030399799977153240009087598651153425878996716407157161984
private theorem row0 : times (d 0) (load A (0 : Fin n)) = timesRows U (L 0) := by decide +kernel
private theorem row1 : times (d 1) (load A (1 : Fin n)) = timesRows U (L 1) := by decide +kernel
private theorem row2 : times (d 2) (load A (2 : Fin n)) = timesRows U (L 2) := by decide +kernel
private theorem row3 : times (d 3) (load A (3 : Fin n)) = timesRows U (L 3) := by decide +kernel
private theorem row4 : times (d 4) (load A (4 : Fin n)) = timesRows U (L 4) := by decide +kernel
private theorem row5 : times (d 5) (load A (5 : Fin n)) = timesRows U (L 5) := by decide +kernel
private theorem row6 : times (d 6) (load A (6 : Fin n)) = timesRows U (L 6) := by decide +kernel
private theorem row7 : times (d 7) (load A (7 : Fin n)) = timesRows U (L 7) := by decide +kernel
private theorem row8 : times (d 8) (load A (8 : Fin n)) = timesRows U (L 8) := by decide +kernel
private theorem row9 : times (d 9) (load A (9 : Fin n)) = timesRows U (L 9) := by decide +kernel
private theorem row10 : times (d 10) (load A (10 : Fin n)) = timesRows U (L 10) := by decide +kernel
private theorem row11 : times (d 11) (load A (11 : Fin n)) = timesRows U (L 11) := by decide +kernel
private theorem row12 : times (d 12) (load A (12 : Fin n)) = timesRows U (L 12) := by decide +kernel
private theorem row13 : times (d 13) (load A (13 : Fin n)) = timesRows U (L 13) := by decide +kernel
private theorem row14 : times (d 14) (load A (14 : Fin n)) = timesRows U (L 14) := by decide +kernel
private theorem row15 : times (d 15) (load A (15 : Fin n)) = timesRows U (L 15) := by decide +kernel
private theorem row16 : times (d 16) (load A (16 : Fin n)) = timesRows U (L 16) := by decide +kernel
private theorem row17 : times (d 17) (load A (17 : Fin n)) = timesRows U (L 17) := by decide +kernel
private theorem row18 : times (d 18) (load A (18 : Fin n)) = timesRows U (L 18) := by decide +kernel
private theorem row19 : times (d 19) (load A (19 : Fin n)) = timesRows U (L 19) := by decide +kernel
private theorem row20 : times (d 20) (load A (20 : Fin n)) = timesRows U (L 20) := by decide +kernel
private theorem row21 : times (d 21) (load A (21 : Fin n)) = timesRows U (L 21) := by decide +kernel
private theorem row22 : times (d 22) (load A (22 : Fin n)) = timesRows U (L 22) := by decide +kernel
private theorem row23 : times (d 23) (load A (23 : Fin n)) = timesRows U (L 23) := by decide +kernel
private theorem row24 : times (d 24) (load A (24 : Fin n)) = timesRows U (L 24) := by decide +kernel
private theorem row25 : times (d 25) (load A (25 : Fin n)) = timesRows U (L 25) := by decide +kernel
private theorem row26 : times (d 26) (load A (26 : Fin n)) = timesRows U (L 26) := by decide +kernel
private theorem row27 : times (d 27) (load A (27 : Fin n)) = timesRows U (L 27) := by decide +kernel
private theorem row28 : times (d 28) (load A (28 : Fin n)) = timesRows U (L 28) := by decide +kernel
private theorem row29 : times (d 29) (load A (29 : Fin n)) = timesRows U (L 29) := by decide +kernel
private theorem row30 : times (d 30) (load A (30 : Fin n)) = timesRows U (L 30) := by decide +kernel
private theorem row31 : times (d 31) (load A (31 : Fin n)) = timesRows U (L 31) := by decide +kernel
private theorem row32 : times (d 32) (load A (32 : Fin n)) = timesRows U (L 32) := by decide +kernel
private theorem row33 : times (d 33) (load A (33 : Fin n)) = timesRows U (L 33) := by decide +kernel
private theorem rows (i : Fin n) : times (d i) (load A i) = timesRows U (L i) := by
  fin_cases i
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25
  · exact row26
  · exact row27
  · exact row28
  · exact row29
  · exact row30
  · exact row31
  · exact row32
  · exact row33
theorem determinant : (mat A : Matrix (Fin n) (Fin n) ℤ).det = value := by
  apply scaled_lu A U L d value _ _ rows
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms determinant
end PaperI.IntegerRows.ResidualC4


namespace PaperI.IntegerRows.ResidualC4
open PaperII.FChart
open PaperII.DChart (atZeroInt)
def rpA (i : Fin 34) : Fin 34 := ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 21, 29, 17, 27, 26, 33, 16, 32, 20, 13, 15, 23, 19, 14, 12, 25, 22, 24, 28, 30, 31] : List (Fin 34)).getD i.val 0
def rpB (i : Fin 34) : Fin 34 := ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 27, 22, 26, 23, 19, 15, 12, 25, 21, 13, 29, 24, 30, 28, 17, 16, 31, 14, 32, 33, 20, 18] : List (Fin 34)).getD i.val 0
def rp : Equiv.Perm (Fin 34) :=
  ⟨rpA, rpB, by unfold Function.LeftInverse; decide +kernel,
    by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩
def cpA (i : Fin 34) : Fin 34 := ([0, 1, 3, 4, 5, 2, 9, 10, 11, 12, 6, 7, 19, 22, 20, 13, 24, 8, 17, 18, 30, 27, 14, 16, 26, 15, 29, 28, 23, 21, 31, 25, 32, 33] : List (Fin 34)).getD i.val 0
def cpB (i : Fin 34) : Fin 34 := ([0, 1, 5, 2, 3, 4, 10, 11, 17, 6, 7, 8, 9, 15, 22, 25, 23, 18, 19, 12, 14, 29, 13, 28, 16, 31, 24, 21, 27, 26, 20, 30, 32, 33] : List (Fin 34)).getD i.val 0
def cp : Equiv.Perm (Fin 34) :=
  ⟨cpA, cpB, by unfold Function.LeftInverse; decide +kernel,
    by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩
private theorem literal_0 : ∀ j : Fin 34, treeMatrix .C4 (rp 0) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 0 j) := by decide +kernel
private theorem literal_1 : ∀ j : Fin 34, treeMatrix .C4 (rp 1) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 1 j) := by decide +kernel
private theorem literal_2 : ∀ j : Fin 34, treeMatrix .C4 (rp 2) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 2 j) := by decide +kernel
private theorem literal_3 : ∀ j : Fin 34, treeMatrix .C4 (rp 3) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 3 j) := by decide +kernel
private theorem literal_4 : ∀ j : Fin 34, treeMatrix .C4 (rp 4) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 4 j) := by decide +kernel
private theorem literal_5 : ∀ j : Fin 34, treeMatrix .C4 (rp 5) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 5 j) := by decide +kernel
private theorem literal_6 : ∀ j : Fin 34, treeMatrix .C4 (rp 6) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 6 j) := by decide +kernel
private theorem literal_7 : ∀ j : Fin 34, treeMatrix .C4 (rp 7) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 7 j) := by decide +kernel
private theorem literal_8 : ∀ j : Fin 34, treeMatrix .C4 (rp 8) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 8 j) := by decide +kernel
private theorem literal_9 : ∀ j : Fin 34, treeMatrix .C4 (rp 9) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 9 j) := by decide +kernel
private theorem literal_10 : ∀ j : Fin 34, treeMatrix .C4 (rp 10) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 10 j) := by decide +kernel
private theorem literal_11 : ∀ j : Fin 34, treeMatrix .C4 (rp 11) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 11 j) := by decide +kernel
private theorem literal_12 : ∀ j : Fin 34, treeMatrix .C4 (rp 12) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 12 j) := by decide +kernel
private theorem literal_13 : ∀ j : Fin 34, treeMatrix .C4 (rp 13) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 13 j) := by decide +kernel
private theorem literal_14 : ∀ j : Fin 34, treeMatrix .C4 (rp 14) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 14 j) := by decide +kernel
private theorem literal_15 : ∀ j : Fin 34, treeMatrix .C4 (rp 15) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 15 j) := by decide +kernel
private theorem literal_16 : ∀ j : Fin 34, treeMatrix .C4 (rp 16) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 16 j) := by decide +kernel
private theorem literal_17 : ∀ j : Fin 34, treeMatrix .C4 (rp 17) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 17 j) := by decide +kernel
private theorem literal_18 : ∀ j : Fin 34, treeMatrix .C4 (rp 18) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 18 j) := by decide +kernel
private theorem literal_19 : ∀ j : Fin 34, treeMatrix .C4 (rp 19) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 19 j) := by decide +kernel
private theorem literal_20 : ∀ j : Fin 34, treeMatrix .C4 (rp 20) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 20 j) := by decide +kernel
private theorem literal_21 : ∀ j : Fin 34, treeMatrix .C4 (rp 21) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 21 j) := by decide +kernel
private theorem literal_22 : ∀ j : Fin 34, treeMatrix .C4 (rp 22) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 22 j) := by decide +kernel
private theorem literal_23 : ∀ j : Fin 34, treeMatrix .C4 (rp 23) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 23 j) := by decide +kernel
private theorem literal_24 : ∀ j : Fin 34, treeMatrix .C4 (rp 24) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 24 j) := by decide +kernel
private theorem literal_25 : ∀ j : Fin 34, treeMatrix .C4 (rp 25) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 25 j) := by decide +kernel
private theorem literal_26 : ∀ j : Fin 34, treeMatrix .C4 (rp 26) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 26 j) := by decide +kernel
private theorem literal_27 : ∀ j : Fin 34, treeMatrix .C4 (rp 27) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 27 j) := by decide +kernel
private theorem literal_28 : ∀ j : Fin 34, treeMatrix .C4 (rp 28) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 28 j) := by decide +kernel
private theorem literal_29 : ∀ j : Fin 34, treeMatrix .C4 (rp 29) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 29 j) := by decide +kernel
private theorem literal_30 : ∀ j : Fin 34, treeMatrix .C4 (rp 30) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 30 j) := by decide +kernel
private theorem literal_31 : ∀ j : Fin 34, treeMatrix .C4 (rp 31) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 31 j) := by decide +kernel
private theorem literal_32 : ∀ j : Fin 34, treeMatrix .C4 (rp 32) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 32 j) := by decide +kernel
private theorem literal_33 : ∀ j : Fin 34, treeMatrix .C4 (rp 33) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 33 j) := by decide +kernel
theorem actual_abs_det :
    |(minorMatrix .C4 (modelStates .C4)).det| = expected .C4 := by
  have hdet : (mat A : Matrix (Fin 34) (Fin 34) ℤ).det = value := by
    exact @Eq.ndrec ℕ n (fun k => (mat A : Matrix (Fin k) (Fin k) ℤ).det = value) determinant 34 rfl
  refine link_integer .C4 A value rp cp ?_ hdet (by decide +kernel)
  intro i
  fin_cases i
  · exact literal_0
  · exact literal_1
  · exact literal_2
  · exact literal_3
  · exact literal_4
  · exact literal_5
  · exact literal_6
  · exact literal_7
  · exact literal_8
  · exact literal_9
  · exact literal_10
  · exact literal_11
  · exact literal_12
  · exact literal_13
  · exact literal_14
  · exact literal_15
  · exact literal_16
  · exact literal_17
  · exact literal_18
  · exact literal_19
  · exact literal_20
  · exact literal_21
  · exact literal_22
  · exact literal_23
  · exact literal_24
  · exact literal_25
  · exact literal_26
  · exact literal_27
  · exact literal_28
  · exact literal_29
  · exact literal_30
  · exact literal_31
  · exact literal_32
  · exact literal_33
#print axioms actual_abs_det
end PaperI.IntegerRows.ResidualC4


namespace PaperII.FChart

theorem exact_table (m : Model) :
    |(minorMatrix m (modelStates m)).det| = expected m := by
  cases m
  · exact PaperI.IntegerRows.ResidualM5.actual_abs_det
  · exact PaperI.IntegerRows.ResidualP4.actual_abs_det
  · exact PaperI.IntegerRows.ResidualC5.actual_abs_det
  · exact PaperI.IntegerRows.ResidualC4.actual_abs_det

#print axioms exact_table
end PaperII.FChart
