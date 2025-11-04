#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct {
  int row;
  int col;
  int (*board)[3];
} parameters;

int walk_rows(parameters *data) {
  for (int i = 0; i < 3; i++) {
    int row[4] = {0};
    for (int j = 0; j < 3; j++) {
      int val = data->board[i][j];
      if (val < 1 || val > 3 || row[val] == 1) return 0;
      row[val] = 1;
    }
  }
  return 1;
}

int walk_cols(parameters *data) {
  for (int i = 0; i < 3; i++) {
    int col[4] = {0};
    for (int j = 0; j < 3; j++) {
      int val = data->board[j][i];
      if (val < 1 || val > 3 || col[val] == 1) return 0;
      col[val] = 1;
    }
  }
  return 1;
}

int check_square(parameters *data) {
  int nums[4] = {0};
  for (int i = data->row; i < data->row + 3; i++) {
    for (int j = data->col; j < data->col + 3; j++) {
      int val = data->board[i][j];
      if (val < 1 || val > 3 || nums[val] == 1) return 0;
      nums[val] = 1;
    }
  }
  return 1;
}

int main(void) {
  int board[3][3] = {{1, 2, 3}, {3, 1, 2}, {2, 3, 1}};

  parameters param_rows_cols = {0, 0, board};
  parameters param_square = {0, 0, board};

  int result_rows = walk_rows(&param_rows_cols);

  int result_cols = walk_cols(&param_rows_cols);

  int result_square = check_square(&param_square);

  if (result_rows && result_cols && result_square) {
    printf("The 3x3 Sudoku Puzzle is solved!\n");
  } else {
    printf("The 3x3 Sudoku Puzzle is NOT solved.\n");
  }

  return 0;
}
