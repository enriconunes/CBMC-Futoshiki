#include <stdio.h>
#include <stdlib.h>

// N can be 9, 16, 25, 36, as long as it's a perfect square, no problem.
// Therefore, the number of rows and columns must be changed to its square root.
#define N 4
#define BLOCK_ROWS 2
#define BLOCK_COLS 2

#if (BLOCK_ROWS * BLOCK_COLS != N)
#error "BLOCK_ROWS * BLOCK_COLS must equal N"
#endif

typedef struct {
  int row;
  int col;
  int (*board)[N];
} parameters;

int walk_rows(parameters *data) {
  for (int i = 0; i < N; i++) {
    int seen[N + 1] = {0};
    for (int j = 0; j < N; j++) {
      int val = data->board[i][j];
      if (val < 1 || val > N || seen[val]) return 0;
      seen[val] = 1;
    }
  }
  return 1;
}

int walk_cols(parameters *data) {
  for (int i = 0; i < N; i++) {
    int seen[N + 1] = {0};
    for (int j = 0; j < N; j++) {
      int val = data->board[j][i];
      if (val < 1 || val > N || seen[val]) return 0;
      seen[val] = 1;
    }
  }
  return 1;
}

int check_square(int board[N][N]) {
  for (int row = 0; row < N; row += BLOCK_ROWS) {
    for (int col = 0; col < N; col += BLOCK_COLS) {
      int seen[N + 1] = {0};
      for (int i = 0; i < BLOCK_ROWS; i++) {
        for (int j = 0; j < BLOCK_COLS; j++) {
          int val = board[row + i][col + j];
          if (val < 1 || val > N || seen[val]) return 0;
          seen[val] = 1;
        }
      }
    }
  }
  return 1;
}

int main(void) {
  /*
      // SUDOKU 16x16 - Change the values above accordingly
      int board[N][N] = {
      {1,  2,  3,  4,  5,  6,  7,  8,  9, 10, 11, 12, 13, 14, 15, 16},
      {5,  6,  7,  8,  1,  2,  3,  4, 13, 14, 15, 16,  9, 10, 11, 12},
      {9, 10, 11, 12, 13, 14, 15, 16,  1,  2,  3,  4,  5,  6,  7,  8},
      {13,14, 15, 16,  9, 10, 11, 12,  5,  6,  7,  8,  1,  2,  3,  4},

      {2,  1,  4,  3,  6,  5,  8,  7, 10,  9, 12, 11, 14, 13, 16, 15},
      {6,  5,  8,  7,  2,  1,  4,  3, 14, 13, 16, 15, 10,  9, 12, 11},
      {10, 9, 12, 11, 14, 13, 16, 15,  2,  1,  4,  3,  6,  5,  8,  7},
      {14,13, 16, 15, 10,  9, 12, 11,  6,  5,  8,  7,  2,  1,  4,  3},

      {3,  4,  1,  2,  7,  8,  5,  6, 11, 12,  9, 10, 15, 16, 13, 14},
      {7,  8,  5,  6,  3,  4,  1,  2, 15, 16, 13, 14, 11, 12,  9, 10},
      {11,12,  9, 10, 15, 16, 13, 14,  3,  4,  1,  2,  7,  8,  5,  6},
      {15,16, 13, 14, 11, 12,  9, 10,  7,  8,  5,  6,  3,  4,  1,  2},

      {4,  3,  2,  1,  8,  7,  6,  5, 12, 11, 10,  9, 16, 15, 14, 13},
      {8,  7,  6,  5,  4,  3,  2,  1, 16, 15, 14, 13, 12, 11, 10,  9},
      {12,11, 10,  9, 16, 15, 14, 13,  4,  3,  2,  1,  8,  7,  6,  5},
      {16,15, 14, 13, 12, 11, 10,  9,  8,  7,  6,  5,  4,  3,  2,  1}
  };
  */

  // dimension 4 in subgrids or 2x2 cells
  int board[N][N] = {{1, 2, 3, 4}, {4, 3, 1, 2}, {3, 4, 2, 1}, {2, 1, 4, 3}};

  parameters params = {0, 0, board};

  int result_rows = walk_rows(&params);
  int result_cols = walk_cols(&params);
  int result_square = check_square(board);

  __CPROVER_assert(
      __CPROVER_forall {
        int i;
        (0 <= i && i < N) ==> (__CPROVER_forall {
                               int j;
                               (0 <= j && j < N) ==>
                                    (board[i][j] >= 1 && board[i][j] <= N)
                             })
      },
      "all values in rows are between 1 and N");

  __CPROVER_assert(
      __CPROVER_forall {
        int i;
        (0 <= i && i < N) ==> (__CPROVER_forall {
                               int a;
                               (0 <= a && a < N) ==>
                                    (__CPROVER_forall {
                                       int b;
                                       (0 <= b && b < N) &&
                                           a != b ==>
                                                (board[i][a] != board[i][b])
                                     })
                             })
      },
      "rows contain distinct values");

  __CPROVER_assert(
      __CPROVER_forall {
        int i;
        (0 <= i && i < N) ==> (__CPROVER_forall {
                               int a;
                               (0 <= a && a < N) ==>
                                    (__CPROVER_forall {
                                       int b;
                                       (0 <= b && b < N) &&
                                           a != b ==>
                                                (board[a][i] != board[b][i])
                                     })
                             })
      },
      "columns contain distinct values");

  __CPROVER_assert(result_rows == 1, "Rows are valid");
  __CPROVER_assert(result_cols == 1, "Columns are valid");
  __CPROVER_assert(result_square == 1, "Squares are valid");

  if (result_rows && result_cols && result_square) {
    printf("The Sudoku %dx%d Puzzle is solved!\n", N, N);
  } else {
    printf("The Sudoku %dx%d Puzzle is NOT solved.\n", N, N);
  }

  return 0;
}
