import AData

namespace PaperI.IntegerRows.ResidualLe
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
[0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 648, 1296, 324, 648, 1296, 0, 1296, 0, 648, 0, 0, 0, 324, 1296, 162, 0, 0, 81, 648, 324, 162],
[0, 0, 0, 1296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2592, 2592, 5184, 5184, 5184, 0, 20736, 0, 20736, 0, 0, 0, 20736, 10368, 20736, 0, 0, 20736, 10368, 10368, 10368],
[0, 0, 1296, 0, 0, 0, 1296, 0, 0, 648, 0, 0, 0, 648, 1296, 648, 1296, 2592, 1296, 5184, 324, 2592, 648, 162, 1296, 1296, 3888, 648, 648, 324, 324, 1944, 972, 486],
[0, 0, 1296, 0, 0, 0, 2592, 0, 0, 2592, 0, 0, 0, 2592, 2592, 10368, 10368, 10368, 10368, 82944, 10368, 82944, 10368, 10368, 5184, 82944, 31104, 82944, 5184, 5184, 82944, 31104, 31104, 31104],
[0, 1296, 0, 0, 0, 3888, 3888, 0, 5832, 5832, 11664, 17496, 26244, 0, 0, 26244, 17496, 11664, 104976, 629856, 236196, 944784, 157464, 354294, 23328, 1417176, 104976, 2125764, 34992, 52488, 3188646, 157464, 236196, 354294],
[0, 0, 0, 0, 1296, 0, 0, 1296, 0, 0, 2592, 1944, 1296, 0, 0, 0, 0, 0, 3888, 5184, 1620, 3240, 2592, 972, 0, 1944, 0, 1134, 0, 0, 648, 0, 0, 0],
[0, 0, 0, 0, 1296, 0, 0, 2592, 0, 0, 5184, 7776, 10368, 0, 0, 0, 0, 0, 15552, 41472, 25920, 51840, 20736, 31104, 0, 62208, 0, 72576, 0, 0, 82944, 0, 0, 0],
[0, 0, 0, 0, 1296, 0, 0, 3888, 0, 0, 7776, 17496, 34992, 0, 0, 0, 0, 0, 34992, 139968, 131220, 262440, 69984, 236196, 0, 472392, 0, 826686, 0, 0, 1417176, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 1296, 0, 0, 0, 1296, 1296, 0, 0, 0, 0, 0, 0, 0, 1296, 1296, 1296, 972, 0, 1296, 0, 972, 0, 0, 648, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 1296, 0, 0, 0, 2592, 5184, 0, 0, 0, 0, 0, 0, 0, 10368, 10368, 5184, 15552, 0, 20736, 0, 31104, 0, 0, 41472, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 1296, 0, 0, 0, 3888, 11664, 0, 0, 0, 0, 0, 0, 0, 34992, 34992, 11664, 78732, 0, 104976, 0, 236196, 0, 0, 472392, 0, 0, 0],
[1296, 0, 0, 0, 1296, 1296, 0, 648, 648, 0, 2592, 1296, 648, 0, 0, 0, 0, 0, 3888, 5184, 972, 2592, 1944, 486, 1296, 1296, 1296, 648, 648, 324, 324, 648, 324, 162],
[0, 1296, 0, 0, 0, 1296, 1296, 0, 648, 648, 1296, 648, 324, 0, 0, 324, 648, 1296, 3888, 7776, 972, 3888, 1944, 486, 2592, 1944, 3888, 972, 1296, 648, 486, 1944, 972, 486],
[1296, 0, 0, 0, 2592, 2592, 0, 2592, 2592, 0, 10368, 10368, 10368, 0, 0, 0, 0, 0, 31104, 82944, 31104, 82944, 31104, 31104, 5184, 82944, 10368, 82944, 5184, 5184, 82944, 10368, 10368, 10368],
[0, 1296, 0, 0, 0, 2592, 2592, 0, 2592, 2592, 5184, 5184, 5184, 0, 0, 5184, 5184, 5184, 31104, 124416, 31104, 124416, 31104, 31104, 10368, 124416, 31104, 124416, 10368, 10368, 124416, 31104, 31104, 31104],
[0, 0, 0, 0, 0, 0, 0, 0, 1296, 0, 0, 1296, 1296, 0, 0, 0, 0, 0, 0, 0, 2592, 3888, 2592, 1944, 0, 3888, 0, 2916, 1296, 1296, 1944, 1296, 1296, 972],
[1296, 0, 0, 0, 3888, 3888, 0, 5832, 5832, 0, 23328, 34992, 52488, 0, 0, 0, 0, 0, 104976, 419904, 236196, 629856, 157464, 354294, 11664, 944784, 34992, 1417176, 17496, 26244, 2125764, 52488, 78732, 118098],
[0, 0, 1296, 0, 0, 0, 3888, 0, 0, 5832, 0, 0, 0, 5832, 3888, 52488, 34992, 23328, 34992, 419904, 78732, 629856, 52488, 118098, 11664, 944784, 104976, 1417176, 17496, 26244, 2125764, 157464, 236196, 354294],
[0, 0, 0, 0, 0, 0, 0, 0, 1296, 0, 0, 2592, 5184, 0, 0, 0, 0, 0, 0, 0, 20736, 31104, 10368, 31104, 0, 62208, 0, 93312, 2592, 5184, 124416, 5184, 10368, 15552],
[0, 0, 0, 0, 0, 1296, 0, 0, 1296, 0, 2592, 1944, 1296, 0, 0, 0, 0, 0, 7776, 15552, 3240, 9720, 5184, 1944, 2592, 5832, 3888, 3402, 1944, 1296, 1944, 2592, 1620, 972],
[0, 0, 0, 0, 0, 1296, 0, 0, 2592, 0, 5184, 7776, 10368, 0, 0, 0, 0, 0, 31104, 124416, 51840, 155520, 41472, 62208, 5184, 186624, 15552, 217728, 7776, 10368, 248832, 20736, 25920, 31104]]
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
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 16, 4, 8, 16, 0, 16, 0, 8, 0, 0, 0, 4, 16, 2, 0, 0, 1, 8, 4, 2],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -8, 12, 8, 0, 0, 48, 0, 56, 0, 0, 0, 60, 16, 62, 0, 0, 63, 24, 28, 30],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 8, 16, 16, 48, 4, 24, 8, 2, 16, 12, 32, 6, 8, 4, 3, 16, 8, 4],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, -12, -8, 0, 4, 24, 0, 6, -12, 36, -16, 42, -4, 0, 45, 0, 8, 12],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 96, 432, 240, 792, 144, 396, 32, 1404, 48, 2358, 24, 36, 3807, 72, 156, 306],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 32, 10, 20, 16, 6, 0, 12, 0, 7, 0, 0, 4, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32, 30, 60, 16, 42, 0, 84, 0, 105, 0, 0, 124, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 20, 0, 36, 0, 72, 0, 175, 0, 0, 360, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -20, 20, -57, 0, -124, 0, -335, 0, 0, -710, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 3, 0, 4, 0, 9, 0, 0, 14, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 4, 0, 18, 0, 0, 50, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 8, 0, 4, 2, 0, 4, 2, 1],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 34, 0, 84, 0, 0, 125, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 4, 6, 0, 12, 14, 15],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -8, 0, 0, -37, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, -5, 8, 8, 6],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 12, 25],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, -12, -29],
[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 7],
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
[(3, 1296), (13, 81)],
[(3, 1296), (13, 324), (14, 324)],
[(2, 1296), (6, 1296), (9, 648), (13, 81), (15, 81)],
[(2, 1296), (6, 2592), (9, 2592), (13, 324), (14, 324), (15, 1296), (16, 1296)],
[(1, 1296), (5, 3888), (6, 3888), (8, 5832), (9, 5832), (10, 11664), (11, 17496), (12, 26244), (15, 6561), (16, 8748), (17, 729)],
[(4, 1296), (7, 1296), (10, 2592), (11, 1944), (12, 1296), (18, 162)],
[(4, 1296), (7, 2592), (10, 5184), (11, 7776), (12, 10368), (18, 648), (19, 648)],
[(4, 1296), (7, 3888), (10, 7776), (11, 17496), (12, 34992), (18, 1458), (19, 2916), (20, 2916)],
[(7, 6480), (11, 6480), (12, 6480), (20, 648), (21, 324)],
[(7, 6480), (11, 12960), (12, 25920), (20, 5184), (21, 2592), (22, 12960)],
[(7, 6480), (11, 19440), (12, 58320), (20, 17496), (21, 8748), (22, 58320), (23, 29160)],
[(0, 6480), (4, 6480), (5, 6480), (7, 3240), (8, 3240), (10, 12960), (11, 6480), (12, 3240), (18, 810), (20, -324), (21, -162), (24, 810)],
[(1, 12960), (5, 12960), (6, 12960), (8, 6480), (9, 6480), (10, 12960), (11, 6480), (12, 3240), (15, 810), (18, 1080), (19, 135), (20, -837), (21, -324), (23, 918), (24, 1620), (25, 54)],
[(0, 6480), (4, 12960), (5, 12960), (7, 12960), (8, 12960), (10, 51840), (11, 51840), (12, 51840), (18, 6480), (19, 6480), (20, -10368), (21, -5184), (22, -25920), (24, 3240), (26, 3240)],
[(1, 110160), (5, 220320), (6, 220320), (8, 220320), (9, 220320), (10, 440640), (11, 440640), (12, 440640), (15, 110160), (16, 110160), (18, 73440), (19, 91800), (20, -172584), (21, -88128), (22, -440640), (23, -7344), (24, 55080), (25, -432), (26, 55080), (27, 6480)],
[(8, 110160), (11, 110160), (12, 110160), (20, 22032), (21, 5508), (22, -55080), (23, -49572), (25, -4536), (27, -810), (28, 13770)],
[(0, 6480), (4, 19440), (5, 19440), (7, 29160), (8, 29160), (10, 116640), (11, 174960), (12, 262440), (18, 21870), (19, 43740), (20, -34992), (21, -39366), (22, -262440), (23, -131220), (24, 7290), (26, 14580), (29, 14580)],
[(2, 110160), (6, 330480), (9, 495720), (13, 61965), (14, 82620), (15, 805545), (16, 1156680), (17, 123930), (18, -523260), (19, -1397655), (20, 1626237), (21, 1751544), (22, 12062520), (23, 6452622), (24, -247860), (25, -14094), (26, -578340), (27, 170100), (29, -743580), (30, 743580)],
[(8, 110160), (11, 220320), (12, 440640), (20, 176256), (21, 44064), (23, -396576), (25, -10368), (27, 17820), (28, 27540), (29, 110160), (30, -330480), (31, 55080)],
[(5, 22032), (8, 22032), (10, 44064), (11, 33048), (12, 22032), (18, 5508), (19, 2754), (20, -8262), (21, -2754), (22, -5508), (23, 13770), (24, 5508), (25, 648), (26, 2754), (27, -81), (29, -2754), (30, 6885), (32, 5508)],
[(5, 22032), (8, 44064), (10, 88128), (11, 132192), (12, 176256), (18, 22032), (19, 44064), (20, -66096), (21, -44064), (22, -264384), (23, -88128), (24, 11016), (25, -2592), (26, 22032), (27, 11340), (29, 11016), (30, -38556), (32, -11016), (33, 11016)]]
def L (i : Fin n) : Sparse n := L0.getD i.val []
def d0 : Vec := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 5, 5, 5, 10, 5, 85, 85, 5, 85, 85, 17, 17]
def d (i : Fin n) : ℤ := d0.getD i.val 0
def value : ℤ := 14324685644372790199708640888292440387243889906349818454971937114539480282526880091445849846359835131529641590784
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
end PaperI.IntegerRows.ResidualLe


namespace PaperI.IntegerRows.ResidualLe
open PaperII.AChart
open PaperII.DChart (atZeroInt)
def rpA (i : Fin 34) : Fin 34 := ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 24, 15, 23, 30, 17, 25, 32, 19, 27, 33, 13, 14, 21, 22, 20, 29, 31, 28, 18, 26] : List (Fin 34)).getD i.val 0
def rpB (i : Fin 34) : Fin 34 := ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 24, 25, 15, 13, 18, 32, 21, 28, 26, 27, 16, 14, 19, 33, 22, 31, 29, 17, 30, 20, 23] : List (Fin 34)).getD i.val 0
def rp : Equiv.Perm (Fin 34) :=
  ⟨rpA, rpB, by unfold Function.LeftInverse; decide +kernel,
    by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩
def cpA (i : Fin 34) : Fin 34 := ([0, 3, 9, 19, 1, 4, 10, 2, 6, 13, 5, 7, 8, 24, 20, 28, 25, 21, 12, 23, 17, 27, 15, 18, 11, 30, 22, 32, 14, 16, 33, 26, 29, 31] : List (Fin 34)).getD i.val 0
def cpB (i : Fin 34) : Fin 34 := ([0, 4, 7, 1, 5, 10, 8, 11, 12, 2, 6, 24, 18, 9, 28, 22, 29, 20, 23, 3, 14, 17, 26, 19, 13, 16, 31, 21, 15, 32, 25, 33, 27, 30] : List (Fin 34)).getD i.val 0
def cp : Equiv.Perm (Fin 34) :=
  ⟨cpA, cpB, by unfold Function.LeftInverse; decide +kernel,
    by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩
private theorem literal_0 : ∀ j : Fin 34, treeMatrix .Le (rp 0) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 0 j) := by decide +kernel
private theorem literal_1 : ∀ j : Fin 34, treeMatrix .Le (rp 1) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 1 j) := by decide +kernel
private theorem literal_2 : ∀ j : Fin 34, treeMatrix .Le (rp 2) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 2 j) := by decide +kernel
private theorem literal_3 : ∀ j : Fin 34, treeMatrix .Le (rp 3) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 3 j) := by decide +kernel
private theorem literal_4 : ∀ j : Fin 34, treeMatrix .Le (rp 4) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 4 j) := by decide +kernel
private theorem literal_5 : ∀ j : Fin 34, treeMatrix .Le (rp 5) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 5 j) := by decide +kernel
private theorem literal_6 : ∀ j : Fin 34, treeMatrix .Le (rp 6) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 6 j) := by decide +kernel
private theorem literal_7 : ∀ j : Fin 34, treeMatrix .Le (rp 7) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 7 j) := by decide +kernel
private theorem literal_8 : ∀ j : Fin 34, treeMatrix .Le (rp 8) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 8 j) := by decide +kernel
private theorem literal_9 : ∀ j : Fin 34, treeMatrix .Le (rp 9) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 9 j) := by decide +kernel
private theorem literal_10 : ∀ j : Fin 34, treeMatrix .Le (rp 10) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 10 j) := by decide +kernel
private theorem literal_11 : ∀ j : Fin 34, treeMatrix .Le (rp 11) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 11 j) := by decide +kernel
private theorem literal_12 : ∀ j : Fin 34, treeMatrix .Le (rp 12) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 12 j) := by decide +kernel
private theorem literal_13 : ∀ j : Fin 34, treeMatrix .Le (rp 13) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 13 j) := by decide +kernel
private theorem literal_14 : ∀ j : Fin 34, treeMatrix .Le (rp 14) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 14 j) := by decide +kernel
private theorem literal_15 : ∀ j : Fin 34, treeMatrix .Le (rp 15) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 15 j) := by decide +kernel
private theorem literal_16 : ∀ j : Fin 34, treeMatrix .Le (rp 16) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 16 j) := by decide +kernel
private theorem literal_17 : ∀ j : Fin 34, treeMatrix .Le (rp 17) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 17 j) := by decide +kernel
private theorem literal_18 : ∀ j : Fin 34, treeMatrix .Le (rp 18) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 18 j) := by decide +kernel
private theorem literal_19 : ∀ j : Fin 34, treeMatrix .Le (rp 19) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 19 j) := by decide +kernel
private theorem literal_20 : ∀ j : Fin 34, treeMatrix .Le (rp 20) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 20 j) := by decide +kernel
private theorem literal_21 : ∀ j : Fin 34, treeMatrix .Le (rp 21) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 21 j) := by decide +kernel
private theorem literal_22 : ∀ j : Fin 34, treeMatrix .Le (rp 22) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 22 j) := by decide +kernel
private theorem literal_23 : ∀ j : Fin 34, treeMatrix .Le (rp 23) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 23 j) := by decide +kernel
private theorem literal_24 : ∀ j : Fin 34, treeMatrix .Le (rp 24) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 24 j) := by decide +kernel
private theorem literal_25 : ∀ j : Fin 34, treeMatrix .Le (rp 25) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 25 j) := by decide +kernel
private theorem literal_26 : ∀ j : Fin 34, treeMatrix .Le (rp 26) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 26 j) := by decide +kernel
private theorem literal_27 : ∀ j : Fin 34, treeMatrix .Le (rp 27) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 27 j) := by decide +kernel
private theorem literal_28 : ∀ j : Fin 34, treeMatrix .Le (rp 28) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 28 j) := by decide +kernel
private theorem literal_29 : ∀ j : Fin 34, treeMatrix .Le (rp 29) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 29 j) := by decide +kernel
private theorem literal_30 : ∀ j : Fin 34, treeMatrix .Le (rp 30) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 30 j) := by decide +kernel
private theorem literal_31 : ∀ j : Fin 34, treeMatrix .Le (rp 31) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 31 j) := by decide +kernel
private theorem literal_32 : ∀ j : Fin 34, treeMatrix .Le (rp 32) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 32 j) := by decide +kernel
private theorem literal_33 : ∀ j : Fin 34, treeMatrix .Le (rp 33) (cp j) = atZeroInt ((mat A : Matrix (Fin 34) (Fin 34) ℤ) 33 j) := by decide +kernel
theorem actual_abs_det :
    |(minorMatrix .Le (modelStates .Le)).det| = expected .Le := by
  have hdet : (mat A : Matrix (Fin 34) (Fin 34) ℤ).det = value := by
    exact @Eq.ndrec ℕ n (fun k => (mat A : Matrix (Fin k) (Fin k) ℤ).det = value) determinant 34 rfl
  refine link_integer .Le A value rp cp ?_ hdet (by decide +kernel)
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
end PaperI.IntegerRows.ResidualLe

